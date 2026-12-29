"""Sharp universal prefix length for triples of primes."""
from functools import cache
from itertools import combinations, product
from math import lcm
from pathlib import Path
import sys
root = Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).resolve().parents[1]
sys.path.insert(0, str(root/'five-covers'))
from upper import polynomial, prime_divisors, resultant, common_roots


@cache
def joint(j,h):
    ans=set()
    for k,t in product(range(1,j),range(1,h)):
        f,g=polynomial(j,k),polynomial(h,t)
        r=resultant(f,g)
        assert r,(j,h,k,t)
        for p in prime_divisors(r)-{2}:
            for x in common_roots(f,g,p):
                ans.add((p,min(x,pow(x,-1,p))))
    return sorted(ans)


def misses(rows, count):
    # Stand-in (13,4) has the common pattern of every large anchor.
    m = max(p for p,x in rows)
    period = lcm(*(p-1 for p,x in rows))
    powers=[1]*len(rows)
    seen=[set() for _ in rows]
    missing=[]
    for j in range(1,m+period):
        hit=False
        for i,(p,x) in enumerate(rows):
            y=powers[i]*x%p
            hit |= (y+1)%p in seen[i]
            seen[i].add(y)
            powers[i]=y
        if j>=2 and not hit:
            missing.append(j)
            if len(missing)==count:break
            if j>=m:
                missing.extend(j+t*period for t in range(1,count-len(missing)+1))
                break
    return tuple(missing)


def main():
    expected = {(3,2):(33,38), (7,3):(4125,125), (13,4):(78,37)}
    for a in expected:
        first=misses([a],3)
        assert first[0] == 3
        assert joint(*first[:2]) == [(5,2)]
        assert misses([a,(5,2)],1) == ((6,) if a[0]==13 else ())
        candidates=set().union(*(joint(*js) for js in combinations(first,2)))
        print(a,first,len(candidates),flush=True)
        best=(max(first),())
        tested=0
        for p,x in sorted(candidates):
            if a[0]!=13 and p==a[0]:continue
            R=(a,(p,x))
            missing=misses(R,2)
            if missing:best=max(best,(max(missing),R))
            if len(missing)<2:continue
            for q,y in joint(*missing):
                if q==p or (a[0]!=13 and q==a[0]):continue
                tested+=1
                indices=misses((*R,(q,y)),1)
                if indices:best=max(best,(indices[0],(*R,(q,y))))
        assert (best[0],tested)==expected[a]
        print('bound',best,'tested',tested,flush=True)
    # Independent lower witnesses by direct exponentiation.
    for b,ps,last in [(5,(3,),3),(17,(5,13),6),(27730,(7,23,251),4125)]:
        assert max(ps) < b*b-b+1
        for j in range(2,last+1):
            # Every earlier power has a representative with k <= p-1.
            hit=any((pow(b,j,p)+1)%p==pow(b,k,p)
                    for p in ps for k in range(1,min(j,p)))
            assert hit==(j<last),(b,j)
    print('Sharpness witnesses passed')

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    main()
