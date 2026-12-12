// Independent CRT traversal using the plan from plan.py.
#include <array>
#include <bit>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <vector>

using U = std::uint64_t;

struct Filter {
    unsigned p;
    std::string keep;
    std::vector<std::vector<U>> mask;
};

struct Checker {
    static constexpr unsigned packed = 10;
    U first, stop, stride, leaves = 1, visited = 0, words = 0, unresolved = 0;
    std::vector<std::vector<U>> columns;
    std::vector<Filter> filters;

    void read() {
        unsigned c, f;
        if (!(std::cin >> first >> stop >> stride >> c >> f) ||
            !first || stop <= first || !stride || (c != 6 && c != 7) || f < packed)
            throw std::runtime_error("bad plan header");
        constexpr U max = std::numeric_limits<U>::max();
        // Bound CRT sums and progression rounding before entering the hot loops.
        if (stride > max / 2 || stop > max - 2 * stride || stop > max - 63)
            throw std::overflow_error("plan endpoints or stride exceed safe multiplier range");
        columns.resize(c);
        for (auto& column : columns) {
            unsigned count;
            if (!(std::cin >> count) || !count) throw std::runtime_error("bad column");
            column.resize(count);
            for (U& x : column)
                if (!(std::cin >> x) || x >= stride) throw std::runtime_error("bad CRT term");
            if (leaves > max / count) throw std::overflow_error("CRT leaf count");
            leaves *= count;
        }
        U width = ((stop - first + stride - 1) / stride + 63) / 64;
        if (leaves > max / width) throw std::overflow_error("CRT word count");
        filters.resize(f);
        for (unsigned j = 0; j < f; ++j) {
            auto& row = filters[j];
            if (!(std::cin >> row.p >> row.keep) || row.p < 2 || row.p > 2000 ||
                row.keep.size() != row.p || row.keep.find_first_not_of("01") != std::string::npos)
                throw std::runtime_error("bad filter");
            if (j >= packed) continue;
            row.mask.resize(row.p);
            for (unsigned r = 0; r < row.p; ++r) {
                row.mask[r].reserve(width);
                // Generate the cycle once by moving one multiplier at a time.
                unsigned x = r, step = stride % row.p;
                for (U w = 0; w < row.p && w < width; ++w) {
                    U mask = 0;
                    for (unsigned b = 0; b < 64; ++b) {
                        if (row.keep[x] == '1') mask |= U(1) << b;
                        x += step;
                        if (x >= row.p) x -= row.p;
                    }
                    row.mask[r].push_back(mask);
                }
                for (U w = row.p; w < width; ++w)
                    row.mask[r].push_back(row.mask[r][w - row.p]);
            }
        }
    }

    void check(U r) {
        ++visited;
        // Lower bound rounding independent of the primary phase calculation.
        U a = (first / stride) * stride + r;
        if (a < first) a += stride;
        if (a >= stop) return;
        U count = (stop - a + stride - 1) / stride;
        U width = (count + 63) / 64;
        words += width;
        std::array<const U*, packed> mask{};
        for (unsigned j = 0; j < packed; ++j) {
            const auto& row = filters[j];
            mask[j] = row.mask[a % row.p].data();
        }
        for (U w = 0; w < width; ++w) {
            U live = mask[0][w] & mask[1][w] & mask[2][w] & mask[3][w] & mask[4][w];
            if (!live) continue;
            live &= mask[5][w] & mask[6][w] & mask[7][w] & mask[8][w] & mask[9][w];
            while (live) {
                U pos = 64 * w + std::countr_zero(live);
                if (pos >= count) break;
                U i = a + stride * pos;
                bool kept = true;
                for (unsigned j = packed; kept && j < filters.size(); ++j) {
                    const auto& row = filters[j];
                    kept = row.keep[i % row.p] == '1';
                }
                if (kept) {
                    ++unresolved;
                    std::cout << "unresolved i=" << i << '\n';
                }
                live &= live - 1;
            }
        }
    }

    void enumerate(U r, unsigned depth) {
        if (depth == columns.size()) {
            check(r);
        } else {
            for (U term : columns[depth]) {
                U next = r + term;
                if (next >= stride) next -= stride;
                enumerate(next, depth + 1);
            }
        }
    }
};

int main() {
    Checker c;
    c.read();
    auto start = std::chrono::steady_clock::now();
    c.enumerate(0, 0);
    if (c.visited != c.leaves) throw std::logic_error("incomplete CRT traversal");
    std::chrono::duration<double> elapsed = std::chrono::steady_clock::now() - start;
    std::cout << "first=" << c.first << " stop=" << c.stop << " stride=" << c.stride
              << " leaves=" << c.leaves << " visited=" << c.visited << " words=" << c.words
              << " unresolved=" << c.unresolved << " seconds=" << elapsed.count() << '\n';
    return c.unresolved ? 1 : 0;
}
