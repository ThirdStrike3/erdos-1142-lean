// Exact divisor sieve for A067527, with CRT and packed periodic masks.
#include <algorithm>
#include <atomic>
#include <bit>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <thread>
#include <vector>

using U = __uint128_t;
using W = uint64_t;

std::string decimal(U n) {
    std::string s;
    do { s += char('0' + n % 10); n /= 10; } while (n);
    std::reverse(s.begin(), s.end());
    return s;
}

U power(int k) { U x = 1; while (k-- > 0) x *= 3; return x; }

U parse(const std::string& s) {
    U n = 0;
    for (char c : s) {
        if (c < '0' || c > '9' || n > (power(52) - (c - '0')) / 10)
            throw std::runtime_error("invalid endpoint");
        n = n * 10 + (c - '0');
    }
    return n;
}

std::vector<int> primes(int limit) {
    std::vector<bool> composite(limit + 1);
    std::vector<int> result;
    for (int p = 2; p <= limit; ++p) {
        if (composite[p]) continue;
        result.push_back(p);
        if (p <= limit / p)
            for (int j = p*p; j <= limit; j += p) composite[j] = true;
    }
    return result;
}

struct Row {
    int p;
    std::vector<uint8_t> good;
    int count;
};

std::vector<Row> rows(U lo, int k, int limit, const std::vector<int>& ps) {
    std::vector<Row> result;
    for (int p : ps) {
        if (p > limit) break;
        Row row{p, std::vector<uint8_t>(p, 1), p};
        for (int e = 1; e <= k; ++e) {
            U x = power(e);
            if (x + p >= lo) continue;
            int r = x % p;
            row.count -= row.good[r];
            row.good[r] = 0;
        }
        if (row.count != p) result.push_back(std::move(row));
    }
    std::sort(result.begin(), result.end(), [](const Row& a, const Row& b) {
        if ((a.count == 1) != (b.count == 1)) return a.count == 1;
        return a.count * b.p == b.count * a.p ? a.p < b.p
                                             : a.count * b.p < b.count * a.p;
    });
    return result;
}

int inverse(W a, int p) {
    int x = a % p;
    for (int i = 1; i < p; ++i)
        if (W(x) * i % p == 1) return i;
    throw std::runtime_error("noninvertible modulus");
}

// Group masks are indexed by word number. Multiplication by 64 is a
// permutation modulo each group, so any CRT lane can use a rotation.
struct Group {
    int p;
    int inv;
    std::vector<W> words;
};

Group make_group(const std::vector<Row>& rs, int start, int stop, W step, bool check) {
    int p = 1;
    for (int i = start; i < stop; ++i) p *= rs[i].p;
    std::vector<uint8_t> bits(p + 63, 1);
    if (check) {
        // Strike progressions after solving step*r = forbidden (mod q).
        for (int i = start; i < stop; ++i) {
            const Row& row = rs[i];
            int inv = inverse(step, row.p);
            for (int r = 0; r < row.p; ++r) {
                if (row.good[r]) continue;
                for (int j = r * inv % row.p; j < p; j += row.p) bits[j] = 0;
            }
        }
    } else {
        for (int r = 0; r < p; ++r) {
            W n = (step % p) * r;
            for (int i = start; i < stop; ++i) bits[r] &= rs[i].good[n % rs[i].p];
        }
    }
    for (int r = p; r < p + 63; ++r) bits[r] = bits[r % p];
    std::vector<W> words(p);
    W mask = 0;
    int word_inverse = inverse(64, p);
    for (int r = 0; r < p + 63; ++r) {
        mask = (mask >> 1) | (W(bits[r]) << 63);
        if (r >= 63) {
            // Inverse of 64 modulo the odd period.
            words[W(r - 63) * word_inverse % p] = mask;
        }
    }
    return {p, inverse((step % p) * 64, p), std::move(words)};
}

struct Outcome {
    W lanes = 0, positions = 0, residual = 0, witnessed = 0;
    std::vector<U> unresolved;
    Outcome& operator+=(const Outcome& rhs) {
        lanes += rhs.lanes; positions += rhs.positions;
        residual += rhs.residual; witnessed += rhs.witnessed;
        unresolved.insert(unresolved.end(), rhs.unresolved.begin(), rhs.unresolved.end());
        return *this;
    }
};

// Every reported rejection has an exact proper divisor. A number left
// unresolved is never counted as rejected or as a term.
bool exact_divisor(U n, const std::vector<int>& ps) {
    for (U x = 3; x < n; x *= 3) {
        U d = n - x;
        for (int p : ps) {
            if (W(p)*p > d) break;
            if (d % p == 0) return true;
        }
    }
    return false;
}

Outcome search(U lo, U hi, int k, int threads, bool check,
               const std::vector<int>& ps) {
    auto rs = rows(lo, k, check ? 523 : 467, ps);
    W step = 1;
    size_t used = 0;
    size_t wheel_size = 1;
    while (used < rs.size() && (rs[used].count == 1 ||
           (used < size_t(check ? 12 : 13) && wheel_size * rs[used].count <= 2000000 &&
            (hi - lo) / step > 16384))) {
        const Row& row = rs[used++];
        if (step > UINT64_MAX / row.p) throw std::runtime_error("wheel overflow");
        step *= row.p;
        wheel_size *= row.count;
    }
    std::vector<W> wheel{0};
    W prefix = 1;
    for (size_t i = 0; i < used; ++i) {
        const Row& row = rs[i];
        // The check run uses the direct CRT sum with the final modulus.
        // The primary run lifts each partial residue one prime at a time.
        W factor = check ? step / row.p : prefix;
        int inv = inverse(factor, row.p);
        std::vector<W> next;
        next.reserve(wheel.size() * row.count);
        for (W a : wheel) {
            for (int r = 0; r < row.p; ++r) {
                if (!row.good[r]) continue;
                W digit = check ? W(r) * inv % row.p
                                : W(r + row.p - a % row.p) * inv % row.p;
                W lifted = check ? (U(a) + W(factor * digit)) % step : a + factor * digit;
                next.push_back(lifted);
            }
        }
        wheel = std::move(next);
        prefix *= row.p;
    }
    // Modulus 2 is forced. All remaining groups are odd.
    std::vector<Group> groups;
    size_t dense = 0;
    for (int g = 0; g < 4 && used < rs.size(); ++g) {
        int end = used;
        int p = 1;
        while (end < int(rs.size()) && end - int(used) < 3 &&
               p <= 740000 / rs[end].p) p *= rs[end++].p;
        if (end == int(used)) break;
        groups.push_back(make_group(rs, used, end, step, check));
        used = end;
        ++dense;
    }
    // After the dense pass, evaluate the remaining phases only for live words.
    for (; used < rs.size(); ++used) groups.push_back(make_group(rs, used, used+1, step, check));

    std::cout << "band lo=" << decimal(lo) << " hi=" << decimal(hi)
              << " k=" << k << " wheel_modulus=" << step
              << " wheel_residues=" << wheel.size() << " dense_groups=" << dense
              << " remaining_filters=" << groups.size() - dense << std::endl;
    std::vector<Outcome> results(threads);
    std::atomic<size_t> cursor{0};
    std::vector<std::thread> workers;
    for (int id = 0; id < threads; ++id) {
        workers.emplace_back([&, id] {
            auto& out = results[id];
            std::vector<int> phase(groups.size());
            std::vector<W> live(2048);
            W lo_residue = lo % step;
            while (true) {
                size_t begin = cursor.fetch_add(32);
                if (begin >= wheel.size()) break;
                for (size_t lane = begin; lane < std::min(begin + 32, wheel.size()); ++lane) {
                    W r = wheel[lane];
                    U a = lo + (r >= lo_residue ? r - lo_residue : step - (lo_residue - r));
                    if (a > hi) continue;
                    W length = (hi - a) / step + 1;
                    ++out.lanes;
                    out.positions += length;
                    for (size_t g = 0; g < groups.size(); ++g)
                        phase[g] = W(a % groups[g].p) * groups[g].inv % groups[g].p;
                    W words = (length + 63) / 64;
                    for (W w = 0; w < words;) {
                        W size = std::min<W>(live.size(), words - w);
                        for (size_t g = 0; g < dense; ++g)
                            size = std::min<W>(size, groups[g].p - phase[g]);
                        if (dense == 4) {
                            const W* a = groups[0].words.data() + phase[0];
                            const W* b = groups[1].words.data() + phase[1];
                            const W* c = groups[2].words.data() + phase[2];
                            const W* d = groups[3].words.data() + phase[3];
                            for (W j = 0; j < size; ++j)
                                live[j] = a[j] & b[j] & c[j] & d[j];
                        } else {
                            std::fill_n(live.begin(), size, ~W(0));
                            for (size_t g = 0; g < dense; ++g) {
                                const W* mask = groups[g].words.data() + phase[g];
                                for (W j = 0; j < size; ++j) live[j] &= mask[j];
                            }
                        }
                        for (size_t g = 0; g < dense; ++g) {
                            phase[g] += size;
                            if (phase[g] == groups[g].p) phase[g] = 0;
                        }
                        for (W j = 0; j < size; ++j) {
                            W v = live[j];
                            if (v && w + j + 1 == words && length % 64)
                                v &= (W(1) << (length % 64)) - 1;
                            for (size_t g = dense; v && g < groups.size(); ++g)
                                v &= groups[g].words[(phase[g] + w + j) % groups[g].p];
                            while (v) {
                                W i = 64*(w + j) + std::countr_zero(v);
                                U n = a + U(step) * i;
                                ++out.residual;
                                if (exact_divisor(n, ps)) ++out.witnessed;
                                else out.unresolved.push_back(n);
                                v &= v - 1;
                            }
                        }
                        w += size;
                    }
                }
            }
        });
    }
    for (auto& worker : workers) worker.join();
    Outcome total;
    for (const auto& result : results) total += result;
    return total;
}

int main(int argc, char** argv) {
    try {
        if (argc < 3 || argc > 5) throw std::runtime_error(
            "usage: search LO HI [THREADS] [check]");
        U lo = parse(argv[1]), hi = parse(argv[2]);
        int threads = argc >= 4 ? std::stoi(argv[3]) : 1;
        bool check = argc == 5 && std::string(argv[4]) == "check";
        if (lo <= 3 || hi < lo || hi > power(52) || threads < 1 || threads > 64 ||
            (argc == 5 && !check))
            throw std::runtime_error("invalid bounds, threads, or mode");
        const auto ps = primes(100000);
        auto timer = std::chrono::steady_clock::now();
        Outcome total;
        // Inclusive intervals. Above the margin all filters through k are safe.
        const int margin = check ? 523 : 467;
        while (lo <= hi) {
            int k = 0;
            while (power(k+1) + margin < lo) ++k;
            U end = std::min(hi, power(k+1) + margin);
            Outcome result;
            if (k < 3) {
                for (U n = lo; n <= end; ++n) {
                    ++result.residual;
                    if (exact_divisor(n, ps)) ++result.witnessed;
                    else result.unresolved.push_back(n);
                }
            } else {
                result = search(lo, end, k, threads, check, ps);
            }
            std::cout << "result lo=" << decimal(lo) << " hi=" << decimal(end)
                      << " lanes=" << result.lanes << " positions=" << result.positions
                      << " residual=" << result.residual << " witnessed=" << result.witnessed
                      << " unresolved=" << result.unresolved.size()
                      << " elapsed_seconds=" << std::chrono::duration<double>(
                             std::chrono::steady_clock::now() - timer).count() << std::endl;
            total += result;
            lo = end + 1;
        }
        std::sort(total.unresolved.begin(), total.unresolved.end());
        for (U n : total.unresolved) std::cout << "unresolved " << decimal(n) << '\n';
        return total.unresolved.empty() ? 0 : 2;
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
