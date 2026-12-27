// Independent exact exclusion for the four bands above 4^18.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using U = std::uint64_t;
using std::vector;
constexpr int limit = 463;
constexpr int block = 64;

bool prime(U n) {
    for (U i=2; i*i<=n; ++i)
        if (n%i==0) return false;
    return n>=2;
}

// A failed Fermat congruence proves compositeness. Confirm all other
// cases by trial division, including Fermat pseudoprimes.
bool exact(U n) {
    for (U x=4; x<n; x*=4) {
        U d=n-x;
        if (d==1 || d==3) continue;
        U a=3, r=1;
        for (U e=d-1; e; e/=2) {
            if (e%2) r=__uint128_t(r)*a%d;
            a=__uint128_t(a)*a%d;
        }
        if (r!=1 || !prime(d)) return false;
    }
    return true;
}

struct Pattern {
    int p, inverse;
    vector<U> words;
};

void check(int k) {
    U x=U(1)<<(2*k), hi=x*4;
    U lo=x+limit+1;
    const vector<int> wheel{37,29,23,19,13,11,2};
    U stride=1;
    for (int p:wheel) stride*=p;
    vector<U> starts{0};
    vector<Pattern> masks;
    for (int p=2; p<=limit; ++p) {
        if (!prime(p)) continue;
        vector<bool> ok(p,true);
        for (U y=x; y>1; y/=4) ok[y%p]=false;
        if (std::count(wheel.begin(),wheel.end(),p)) {
            // Absolute CRT basis vector for p.
            U unit=stride/p;
            while (unit%p!=1) unit+=stride/p;
            vector<U> next;
            for (int i=0;i<p;++i) if (ok[i])
                for (U a:starts) next.push_back((a+i*unit)%stride);
            starts.swap(next);
        } else {
            // Offset t in this periodic stream starts at residue 64*stride*t.
            int inv=1;
            while (64*stride*inv%p!=1) ++inv;
            Pattern m{p,inv,vector<U>(p+block)};
            for (U i=0;i<m.words.size()*64;++i)
                if (ok[i*stride%p]) m.words[i/64]|=U(1)<<(i%64);
            masks.push_back(m);
        }
    }
    U calls=0, hits=0;
    auto test=[&](U n) {
        ++calls;
        if (exact(n)) {
            std::cout<<"hit "<<n<<std::endl;
            ++hits;
        }
    };
    for (U n=x+1;n<lo;++n) test(n);
    for (U r:starts) {
        for (U a=lo+(r+stride-lo%stride)%stride;a<=hi;a+=64*block*stride) {
            U words[block];
            std::fill_n(words,block,~U(0));
            int used=block;
            for (const auto& m:masks) {
                auto ptr=m.words.data()+a*m.inverse%m.p;
                for (int j=0;j<used;++j) words[j]&=ptr[j];
                while (used && !words[used-1]) --used;
                if (!used) break;
            }
            for (int i=0;i<used;++i)
                for (U v=words[i];v;v&=v-1) {
                    U n=a+stride*(64*i+__builtin_ctzll(v));
                    if (n<=hi) test(n);
                }
        }
    }
    std::cout<<x+1<<" "<<hi<<" tested "<<calls<<" hits "<<hits<<std::endl;
}

int main() {
    assert(exact(5) && exact(6) && exact(17) && !exact(8));
    assert(!exact(95)); // 91 is a base-3 pseudoprime.
    for (int k=18;k<=21;++k) check(k);
}
