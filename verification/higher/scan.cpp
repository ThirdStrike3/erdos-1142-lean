// Fixed problem sizes only. All candidate and stride arithmetic fits in uint64_t.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <string>
#include <utility>
#include <vector>

using U = std::uint64_t;
using std::vector;
constexpr int limit = 251;
vector<U> powers;
vector<std::pair<U, int>> hits;
U checked = 0;

// Fermat can only reject. Every accepted difference gets full trial division.
bool possible(U d) {
    if (d <= 2) return true;
    if (!(d & 1)) return false;
    U r = 1, a = 2;
    for (U e = d-1; e; e >>= 1) {
        if (e & 1) r = (__uint128_t)r*a % d;
        a = (__uint128_t)a*a % d;
    }
    return r == 1;
}

void test(U n) {
    ++checked;
    int type = 2;
    for (U x : powers) {
        if (x >= n) break;
        if (n-x == 1) type = 1;
        if (!possible(n-x)) return;
    }
    for (U x : powers) {
        if (x >= n) break;
        for (U f = 2; f*f <= n-x; ++f)
            if ((n-x)%f == 0) return;
    }
    hits.emplace_back(n, type);
}

struct Filter {
    int p;
    bool forbidden[limit]{};
    U mask[limit]{};
};

void band(U lo, U hi, const vector<int>& wheel) {
    vector<Filter> filters;
    for (int p = 2; p <= limit; ++p) {
        bool prime = true;
        for (int i = 2; i*i <= p; ++i)
            if (p%i == 0) prime = false;
        if (!prime) continue;
        Filter f{};
        f.p = p;
        for (U x : powers)
            if (x + limit < lo) f.forbidden[x%p] = true;
        filters.push_back(f);
    }
    U step = 1;
    vector<U> starts{lo};
    for (int p : wheel) {
        if (step*65536 > hi-lo) break;
        auto it = std::find_if(filters.begin(), filters.end(),
                               [p](const Filter& f){ return f.p == p; });
        vector<U> next;
        for (U a : starts)
            for (U n = a; n <= hi && n < a+step*p; n += step)
                if (!it->forbidden[n%p]) next.push_back(n);
        starts.swap(next);
        step *= p;
        filters.erase(it);
    }
    for (auto& f : filters)
        for (int r = 0; r < f.p; ++r)
            for (int j = 0; j < 64; ++j)
                if (!f.forbidden[(r+j*step)%f.p]) f.mask[r] |= U(1)<<j;

    for (U start : starts)
        for (U a = start; a <= hi; a += 64*step) {
            U bits = ~U(0);
            for (const auto& f : filters) {
                bits &= f.mask[a%f.p];
                if (!bits) break;
            }
            for (; bits; bits &= bits-1) {
                U n = a + step*__builtin_ctzll(bits);
                if (n <= hi) test(n);
            }
        }
}

int main(int argc, char** argv) {
    if (argc != 2 || (std::string(argv[1]) != "4" && std::string(argv[1]) != "5"))
        return 1;
    int b = argv[1][0]-'0';
    U end = 1;
    for (int i = 0; i < (b == 4 ? 19 : 21); ++i)
        powers.push_back(end *= b);
    const vector<int> wheel = b == 4 ? vector<int>{2,3,5,7,11,13,19}
                                      : vector<int>{2,3,7,17,23,37,11,19};
    for (U x : powers) {
        if (x == end) break;
        U hi = x*b;
        for (U n = x+1; n <= std::min(hi, x+limit); ++n) test(n);
        if (hi > x+limit) band(x+limit+1, hi, wheel);
    }
    std::sort(hits.begin(), hits.end());
    std::cout << "{\"base\":" << b << ",\"lo\":" << b+1 << ",\"hi\":" << end
              << ",\"cpp_checked\":" << checked << ",\"hits\":[";
    bool first = true;
    for (auto [n,t] : hits) {
        if (!first) std::cout << ',';
        std::cout << '[' << n << ',' << t << ']';
        first = false;
    }
    std::cout << "]}\n";
}
