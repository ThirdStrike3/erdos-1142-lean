"""Finite certificate for the two minimum universal sets. Standard library only."""
from itertools import combinations, product
from math import isqrt, lcm

EXPS = (3, 5, 7, 9, 11, 15)
EXCLUDED = {2, 3, 5, 7, 17}

def polynomial(j, k):
    return [1 if i in (0, j) else -1 if i == k else 0 for i in range(j+1)]

def determinant(matrix):
    """Bareiss elimination with integral row swaps."""
    a = [row[:] for row in matrix]
    n, sign, prior = len(a), 1, 1
    for k in range(n-1):
        swap = next((r for r in range(k,n) if a[r][k]), None)
        if swap is None:
            return 0
        if swap != k:
            a[k],a[swap] = a[swap],a[k]
            sign = -sign
        pivot = a[k][k]
        for i in range(k+1,n):
            for j in range(k+1,n):
                num = pivot*a[i][j]-a[i][k]*a[k][j]
                a[i][j], remainder = divmod(num,prior)
                assert remainder == 0
            a[i][k] = 0
        prior = pivot
    return sign*a[-1][-1]

def resultant(f,g):
    m,n = len(f)-1,len(g)-1
    rows = [[0]*i+f+[0]*(n-1-i) for i in range(n)]
    rows += [[0]*i+g+[0]*(m-1-i) for i in range(m)]
    return determinant(rows)

def prime_factors(n):
    assert n > 0
    found = set()
    for p in range(2,isqrt(n)+1):
        if p*p > n:
            break
        if n%p == 0:
            found.add(p)
            while n%p == 0:
                n //= p
    if n > 1:
        found.add(n)
    return found

def mask(b,p):
    powers = [pow(b,j,p) for j in range(1,max(EXPS)+1)]
    return sum(1<<i for i,j in enumerate(EXPS)
               if (powers[j-1]+1)%p in powers[:j-1])

def cover_fixed(base, primes):
    high = max(primes)
    assert base*base-base+1 > high
    assert all(p > 1 and all(p%d for d in range(2,isqrt(p)+1)) for p in primes)
    ps = [(p,[pow(base,k,p) for k in range(1,p)]) for p in primes]
    period = lcm(*(p-1 for p in primes))
    assert all(any((pow(base,j,p)+1)%p in powers[:j-1] for p,powers in ps)
               for j in range(2,high+period))
    assert base%15 not in (2,8) and base%35 not in (3,12,17,33)

def main():
    candidates = set()
    for j,h in combinations(EXPS,2):
        for k,l in product(range(1,j),range(1,h)):
            v = abs(resultant(polynomial(j,k),polynomial(h,l)))
            candidates.update(prime_factors(v))
    candidates -= EXCLUDED
    assert len(candidates)==90 and max(candidates)==5801
    signatures = [(p,m) for p in sorted(candidates)
                  for m in sorted({mask(b,p) for b in range(p)}) if m.bit_count()>=2]
    assert len(signatures)==167
    assert all(m.bit_count() <= 4 for _,m in signatures)
    full = (1<<len(EXPS))-1
    assert all(m|n != full for (p,m),(q,n) in combinations(signatures,2) if p!=q)

    examples=((266,(3,17,23)),(57,(5,11,31)),(89,(7,13,19)),
              (66,(7,23,29)),(1304,(3,17,41)),(127,(5,13,19)))
    for b,ps in examples:
        cover_fixed(b,ps)
    disjoint=[ps for _,ps in examples[:3]]
    assert len(set().union(*map(set,disjoint)))==9
    remaining={tuple(sorted(s)) for s in product(*disjoint)
               if all(set(s)&set(ps) for _, ps in examples)}
    assert remaining=={(3,5,7),(5,7,17)}
    # Recompute from the full union, since a deleted row can be
    # one of the three disjoint rows used to derive the 27 choices.
    pool = sorted({p for _, row in examples for p in row})
    extra = [[] for _ in examples]
    for triple in combinations(pool, 3):
        missed = [i for i, (_, row) in enumerate(examples)
                  if set(triple).isdisjoint(row)]
        if len(missed) == 1:
            extra[missed[0]].append(triple)
    assert list(map(len, extra)) == [1, 14, 5, 12, 7, 4]
    for (base, _), choices in zip(examples, extra):
        print(f"Without {base}: {len(choices)} additional triples in union, e.g. {choices[0]}")
    print("90 candidate primes, 167 signatures. No two distinct primes cover the six odd exponents.")
    print("Six genuine cover witnesses leave exactly {3,5,7} and {5,7,17} as optimal universal sets.")

if __name__ == "__main__":
    main()
