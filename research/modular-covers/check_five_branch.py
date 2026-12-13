"""Classify the fixed auxiliary primes in genuine covers containing 5."""
from itertools import product
from math import lcm
from check_optimal_sets import polynomial, prime_factors, resultant


def hits(base,prime,j,first):
    return first.get((pow(base,j,prime)+1)%prime,j)<j


def table():
    candidates=set()
    for k,l in product(range(1,6),range(1,18)):
        candidates.update(prime_factors(abs(resultant(polynomial(6,k),polynomial(18,l)))))
    candidates-={2,3,5}
    result={}
    for r in sorted(candidates):
        allowed=[]
        for a in range(1,r):
            if r == 7 and a in (3, 5):
                continue  # These residues already give the pair {5, 7}.
            first={}
            for k in range(1,r):
                first.setdefault(pow(a,k,r),k)
            if not (hits(a,r,6,first) and hits(a,r,18,first)):
                continue
            period=lcm(12,r-1)
            if all(hits(a,r,j,first) for j in range(6,max(r,6)+period,12)):
                allowed.append(a)
        if allowed:
            result[r]=allowed
    return candidates,result


if __name__=='__main__':
    cs,rs=table()
    print("Candidate primes after exclusions:",sorted(cs))
    print("Auxiliary residues:")
    for p,vs in rs.items(): print(p,len(vs),vs)
