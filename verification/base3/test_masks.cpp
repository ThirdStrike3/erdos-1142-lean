// Check packed phase indexing against exact modular arithmetic.
#define main search_main
#include "search.cpp"
#undef main

#include <cassert>
#include <random>

void test_masks(int exponent, W step) {
    const U max_power = power(exponent);
    const U lo = max_power + 524;
    const auto ps = primes(523);
    auto filters = rows(lo, exponent, 523, ps);
    std::erase_if(filters, [step](const Row& row) { return step % row.p == 0; });
    std::mt19937_64 random(1142);
    int tested = 0;
    for (size_t i = 0; i < filters.size();) {
        int end = std::min(i + 3, filters.size());
        W period = 1;
        for (int j = i; j < end; ++j) period *= filters[j].p;
        if (period > 740000) end = i + 1;
        auto a = make_group(filters, i, end, step, false);
        auto b = make_group(filters, i, end, step, true);
        assert(a.p == b.p && a.inv == b.inv && a.words == b.words);
        for (int sample = 0; sample < 120; ++sample) {
            U start = lo + random();
            W w = random() % 1000000;
            W word = a.words[(W(start % a.p) * a.inv + w) % a.p];
            for (int bit = 0; bit < 64; ++bit) {
                U n = start + U(step) * (64*w + bit);
                bool allowed = true;
                for (int j = i; j < end; ++j) {
                    unsigned p = filters[j].p;
                    for (U x = 3; x <= max_power; x *= 3)
                        if (n > x + p && (n-x) % p == 0) allowed = false;
                }
                assert(bool((word >> bit) & 1) == allowed);
                ++tested;
            }
        }
        i = end;
    }
    std::cout << "Checked " << tested << " mask bits against exact division at k="
              << exponent << ".\n";
}

int main() {
    test_masks(45, 27033343920160130ULL);
    test_masks(50, 32895996818508110ULL);
    test_masks(51, 32895996818508110ULL);
}
