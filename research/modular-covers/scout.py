from check import passes, witness, pair
from math import isqrt, prod, lcm

def primes(limit):
    return [p for p in range(3,limit+1,2) if all(p%d for d in range(2,isqrt(p)+1))]

def prefix_mask(p, b, end):
    orbit=witness(p,b)
    return sum(1<<(j-2) for j in range(2,end+1) if 0<orbit[(j-1)%len(orbit)]<j)

def crt(entries):
    b,m=0,1
    for p,r in entries:
        b+=(r-b)*pow(m,-1,p)%p*m
        m*=p
    return b

def search(limit, end=12):
    ps=[p for p in primes(limit) if p not in (5,7)]
    full=(1<<(end-1))-1
    entries=[(p,b,mask) for p in ps for b in range(1,p) if (mask:=prefix_mask(p,b,end))]
    groups=[[x for x in entries if x[2]>>i&1] for i in range(end-1)]
    seen=set()
    for p,a,u in groups[0]:
        rem=full^u
        first=(rem&-rem).bit_length()-1
        for q,b,v in groups[first]:
            if p==q: continue
            rem=full^(u|v)
            assert rem # No pair without 5 covers the prefix.
            first=(rem&-rem).bit_length()-1
            for r,c,w in groups[first]:
                if r in (p,q) or rem&w!=rem:continue
                key=tuple(sorted(((p,a),(q,b),(r,c))))
                if key in seen:continue
                seen.add(key)
                b0=crt(key)
                qs=tuple(q for q,_ in key)
                if passes(b0,qs):
                    assert any(not pair(s) for s in range(b0,lcm(prod(qs),105),prod(qs)))
                    yield qs,b0
if __name__=='__main__':
    import sys
    print(*sorted(search(int(sys.argv[1]))),sep='\n')
