// Exhaustive search for both base-2 conventions by proper-divisor exclusions.
#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <limits>
#include <gmpxx.h>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>
#if defined(__AVX512F__) && !defined(SCALAR_MASKS)
#include <immintrin.h>
#endif

using U = std::uint64_t;
using Big = mpz_class;

static_assert(std::numeric_limits<unsigned long>::digits == std::numeric_limits<U>::digits);

static U checked_multiplier(const Big& n) {
    if (n < 0 || !n.fits_ulong_p()) throw std::overflow_error("multiplier exceeds 64 bits");
    return n.get_ui();
}

static bool prime(unsigned p) {
    if (p < 2) return false;
    for (unsigned d = 2; d * d <= p; ++d)
        if (p % d == 0) return false;
    return true;
}

static unsigned inverse(U x, unsigned p) {
    for (unsigned a = 1; a < p; ++a)
        if ((x % p) * a % p == 1) return a;
    throw std::logic_error("noninvertible CRT step");
}

static Big forced(Big lower) {
    Big product = 1;
    const auto bits = mpz_sizeinbase(lower.get_mpz_t(), 2);
    for (unsigned q = 3; q <= bits; q += 2) {
        if (!prime(q) || lower < (Big(1) << (q - 1)) + q) continue;
        std::vector<bool> residues(q, false);
        unsigned r = 1;
        for (unsigned k = 1; k < q; ++k) {
            r = 2 * r % q;
            residues[r] = true;
        }
        if (std::count(residues.begin(), residues.end(), true) == q - 1)
            product *= q;
    }
    return product;
}

struct Row {
    unsigned p;
    std::vector<unsigned> witness;
    std::vector<unsigned> allowed;
    std::vector<U> words;
    unsigned phase_factor = 0;
};

struct Search {
    static constexpr unsigned packed_rows = 10;
    Big lower, upper, m;
    U first, stop, stride = 1, limit;
    unsigned k, modulus_limit;
    bool alternate;
    std::vector<Row> rows;
    std::vector<unsigned> wheel;
    std::vector<std::vector<std::vector<U>>> steps;
    std::array<const Row*, packed_rows> packed{};
    std::vector<const Row*> tail;
    U leaves = 0, visited = 0, words = 0, unresolved = 0;

    Search(unsigned bit, unsigned cap, U leaf_limit, bool alt,
           U skip = 0, U span = 0)
        : lower(Big(1) << bit), upper(Big(1) << (bit + 1)), m(forced(lower)),
          limit(leaf_limit), k(bit), modulus_limit(cap), alternate(alt) {
        // No multiple of m lies strictly between lower and this first candidate.
        // Apply any additional critical-prime thresholds in that empty interval.
        m = forced(m * (lower / m + 1) - 1);
        first = checked_multiplier(lower / m + 1);
        stop = checked_multiplier(upper / m + 1);
        if (skip || span) {
            if (!span || skip >= stop - first || span > stop - first - skip)
                throw std::invalid_argument("invalid multiplier slice");
            first += skip;
            stop = first + span;
            lower = std::max(lower, Big(m * (first - 1)));
            upper = std::min(upper, Big(m * (stop - 1)));
        }
        const Big least = m * first;
        std::vector<Big> powers;
        for (unsigned e = 0; e <= k; ++e) powers.push_back(Big(1) << e);
        for (unsigned p = 2; p <= modulus_limit; ++p) {
            if (!prime(p) || m % p == 0) continue;
            Row row{p, std::vector<unsigned>(p), {}, {}};
            const unsigned inv = inverse(mpz_fdiv_ui(m.get_mpz_t(), p), p);
            unsigned power_residue = 1;
            for (unsigned e = 1; e <= k && powers[e] + p < least; ++e) {
                power_residue = 2 * power_residue % p;
                unsigned r = power_residue * inv % p;
                if (!row.witness[r]) row.witness[r] = e;
            }
            for (unsigned r = 0; r < p; ++r)
                if (!row.witness[r]) row.allowed.push_back(r);
            rows.push_back(std::move(row));
        }
        std::sort(rows.begin(), rows.end(), [](const Row& a, const Row& b) {
            auto x = a.allowed.size() * b.p;
            auto y = b.allowed.size() * a.p;
            return x == y ? a.p < b.p : x < y;
        });
    }

    void prepare(unsigned wheel_size) {
        auto find = [this](unsigned p) {
            for (unsigned j = 0; j < rows.size(); ++j)
                if (rows[j].p == p) return j;
            throw std::logic_error("wheel modulus missing");
        };
        wheel.push_back(find(2));
        for (unsigned j = 0; wheel.size() < wheel_size; ++j) {
            if (j >= rows.size()) throw std::logic_error("insufficient wheel rows");
            if (rows[j].p != 2) wheel.push_back(j);
        }
        // Independent second pass uses a different wheel and progression partition.
        if (alternate) wheel.back() = find(197);
        constexpr U max = std::numeric_limits<U>::max();
        for (unsigned j : wheel) {
            const Row& row = rows[j];
            unsigned p = row.p;
            if (stride > max / p) throw std::overflow_error("CRT stride");
            unsigned inv = inverse(stride, p);
            auto& level = steps.emplace_back(p);
            for (unsigned r = 0; r < p; ++r) {
                for (unsigned s : row.allowed) {
                    unsigned t = ((s + p - r) * inv) % p;
                    level[r].push_back(stride * t);
                }
            }
            stride *= p;
        }

        // Cover CRT sums, progression rounding and rounding up to whole words.
        if (stride > max / 2 || stop > max - 2 * stride || stop > max - 63)
            throw std::overflow_error("endpoints or stride exceed safe multiplier range");

        unsigned count = 0;
        for (unsigned j = 0; j < rows.size(); ++j) {
            if (std::find(wheel.begin(), wheel.end(), j) != wheel.end()) continue;
            Row& row = rows[j];
            if (count == packed_rows) {
                tail.push_back(&row);
                continue;
            }
            unsigned p = row.p;
            unsigned step = unsigned(stride % p);
            unsigned word_step = (64 * step) % p;
            row.phase_factor = inverse(word_step, p);
            for (unsigned w = 0; w < p; ++w) {
                U mask = 0;
                for (unsigned b = 0; b < 64; ++b)
                    if (!row.witness[(w * word_step + b * step) % p])
                        mask |= U(1) << b;
                row.words.push_back(mask);
            }
            // Duplicate the period so the hot loop can index contiguous words.
            U max_words = ((stop - first + stride - 1) / stride + 63) / 64;
            row.words.reserve(p + max_words);
            for (U j = 0; j < max_words; ++j)
                row.words.push_back(row.words[j % p]);
            packed[count++] = &row;
        }
        if (count != packed_rows) throw std::logic_error("insufficient packed rows");
    }

    void candidate(U i) {
        for (const Row* row : tail) {
            unsigned p = row->p;
            unsigned e = row->witness[i % p];
            if (!e) continue;
            Big difference = m * i - (Big(1) << e);
            if (difference <= p || difference % p != 0)
                throw std::logic_error("invalid final divisor witness");
            return;
        }
        ++unresolved;
        std::cout << "unresolved n=" << Big(m * i) << " i=" << i << '\n';
    }

    void leaf(U r) {
        ++visited;
        U a = first + (r + stride - first % stride) % stride;
        if (a >= stop) return;
        U count = (stop - 1 - a) / stride + 1;
        std::array<const U*, packed_rows> masks{};
        for (unsigned j = 0; j < packed_rows; ++j) {
            auto p = packed[j]->p;
            unsigned phase = unsigned(a % p) * packed[j]->phase_factor % p;
            masks[j] = packed[j]->words.data() + phase;
        }
        auto nwords = (count + 63) / 64;
        words += nwords;
        U w = 0;
#if defined(__AVX512F__) && !defined(SCALAR_MASKS)
        // Leave the final word to the scalar loop, which clips it to count.
        for (; w + 8 < nwords; w += 8) {
            __m512i live = _mm512_loadu_si512(masks[0] + w);
            for (unsigned j = 1; j < 4; ++j)
                live = _mm512_and_si512(live, _mm512_loadu_si512(masks[j] + w));
            if (!_mm512_test_epi64_mask(live, live)) continue;
            for (unsigned j = 4; j < packed_rows; ++j)
                live = _mm512_and_si512(live, _mm512_loadu_si512(masks[j] + w));
            unsigned lanes = _mm512_test_epi64_mask(live, live);
            if (!lanes) continue;
            std::array<U, 8> bits;
            _mm512_storeu_si512(bits.data(), live);
            while (lanes) {
                unsigned lane = std::countr_zero(lanes);
                check_word(a, w + lane, bits[lane]);
                lanes &= lanes - 1;
            }
        }
#endif
        for (; w < nwords; ++w) {
            U live = masks[0][w] & masks[1][w] & masks[2][w] & masks[3][w];
            if (!live) continue;
            live &= masks[4][w] & masks[5][w] & masks[6][w];
            if (!live) continue;
            live &= masks[7][w] & masks[8][w] & masks[9][w];
            if (w + 1 == nwords && count % 64)
                live &= (U(1) << (count % 64)) - 1;
            check_word(a, w, live);
        }
    }

    void check_word(U a, U w, U live) {
        while (live) {
            auto b = std::countr_zero(live);
            candidate(a + (64 * w + b) * stride);
            live &= live - 1;
        }
    }

    void walk(U r, unsigned j) {
        if (limit && visited >= limit) return;
        if (j == wheel.size()) {
            leaf(r);
            return;
        }
        unsigned p = rows[wheel[j]].p;
        for (U d : steps[j][r % p]) walk(r + d, j + 1);
    }

    void run(bool estimate) {
        leaves = 1;
        constexpr U max = std::numeric_limits<U>::max();
        for (unsigned j : wheel) {
            U count = rows[j].allowed.size();
            if (count && leaves > max / count) throw std::overflow_error("CRT leaf count");
            leaves *= count;
        }
        U per_leaf = ((stop - first + stride - 1) / stride + 63) / 64;
        if (leaves > max / per_leaf) throw std::overflow_error("CRT word count");
        std::cout << "lower_exclusive=" << lower
                  << " upper_inclusive=" << upper << " product=" << m
                  << " first=" << first << " stop=" << stop << " stride=" << stride
                  << " leaves=" << leaves << " max_words=" << leaves * per_leaf
                  << " max_modulus=" << modulus_limit << " wheel=";
        for (unsigned j : wheel) std::cout << rows[j].p << ',';
        std::cout << std::endl;
        if (estimate) return;
        auto start = std::chrono::steady_clock::now();
        walk(0, 0);
        if (!limit && visited != leaves) throw std::logic_error("incomplete walk");
        std::chrono::duration<double> elapsed = std::chrono::steady_clock::now() - start;
        std::cout << "visited=" << visited << " words=" << words
                  << " unresolved=" << unresolved << " seconds=" << elapsed.count()
                  << " complete=" << (visited == leaves) << std::endl;
    }
};

int main(int argc, char** argv) {
    // BIT WHEEL_SIZE [LEAF_LIMIT] [ALTERNATE] [ESTIMATE] [MODULUS_LIMIT] [SKIP SPAN]
    if (argc < 3 || argc > 9 || argc == 8)
        throw std::invalid_argument("expected BIT WHEEL_SIZE [LEAF_LIMIT] [ALTERNATE] [ESTIMATE] [MODULUS_LIMIT] [SKIP SPAN]");
    auto bit = std::stoul(argv[1]), size = std::stoul(argv[2]);
    if (bit < 114 || bit > 138 || size < 2 || size > 8)
        throw std::invalid_argument("expected BIT 114..138 and WHEEL_SIZE 2..8");
    U limit = argc > 3 ? std::stoull(argv[3]) : 0;
    bool alternate = argc > 4 && std::stoi(argv[4]);
    bool estimate = argc > 5 && std::stoi(argv[5]);
    auto cap = argc > 6 ? std::stoul(argv[6]) : 467;
    if (cap < 200 || cap > 2000) throw std::invalid_argument("modulus limit 200..2000");
    U skip = argc == 9 ? std::stoull(argv[7]) : 0;
    U span = argc == 9 ? std::stoull(argv[8]) : 0;
    Search search(bit, cap, limit, alternate, skip, span);
    search.prepare(size);
    search.run(estimate);
    return search.unresolved ? 1 : 0;
}
