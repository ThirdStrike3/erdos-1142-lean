"""Unrestricted minimum number of individual tests for up to three primes."""
from math import lcm
from spectrum import enumerate_tests, gaps, witness, isolated
from cutoff import misses

early = {2,3,4,5,6,7,9,15,18,33}
T = early | {11,13,21,30,78,99,13833,1876875}

# Each key gives the entire finite failure set of its row.
finite = {
    (2,): ((13,2),(17,10),(5,2)),
    (3,): ((7,3),(13,2)),
    (4,): isolated[4],
    (5,): isolated[5],
    (6,): isolated[6],
    (9,): isolated[9],
    (11,): ((3,2),(17,11),(7,2)),
    (13,): ((3,2),(17,10),(23,11)),
    (15,): isolated[15],
    (21,): ((7,3),(61,26),(43,30)),
    (30,): ((13,4),(5,2),(41,22)),
    (33,): ((7,3),(11,3),(37,17)),
    (99,): ((7,3),(23,15),(193,135)),
    (18,54): isolated[18],
    (42,66,78,90): ((13,4),(5,2),(97,41)),
}
extra = [isolated[7], ((7,3),(23,13),(47,6)), ((7,3),(23,15),(79,3))]


def failure_pattern(R):
    # The powers used at j are precisely those at exponents 1 through j-1.
    pmax=max(p for p,x in R)
    periods=[next(t for t in range(1,p) if pow(x,t,p)==1) for p,x in R]
    period=lcm(*periods)
    power=[1]*len(R)
    seen=[set() for _ in R]
    failed=set()
    for j in range(1,pmax+period):
        ok=False
        for i,(p,x) in enumerate(R):
            power[i]=power[i]*x%p
            ok |= (power[i]+1)%p in seen[i]
            seen[i].add(power[i])
        if not ok and j>=2:
            failed.add(j)
    return failed,pmax,period


def endpoint(C):
    fixed=T-{13833,1876875}
    rows=sorted({tuple(sorted(R)) for R in C if len(R)==3
                 and misses(R,1) and not gaps(R,fixed)})
    assert len(rows)==16
    # Beyond the first few tests, the shared 7 restricts misses to 3 mod 6.
    assert all((7,3) in R and not gaps(R,range(2,10)) for R in rows)
    for R in rows:
        witness(R)
    patterns=[failure_pattern(R) for R in rows]
    assert all(d%6==0 for failed,m,d in patterns)
    assert all(all(j%6==3 for j in failed) for failed,m,d in patterns)
    first={}
    pairs={}
    found=set()
    for j in range(3,max(T)+1,6):
        mask=0
        for i,(failed,m,d) in enumerate(patterns):
            if (j if j<m else m+(j-m)%d) not in failed:
                mask |= 1<<i
        if mask in first:
            continue
        first[mask]=j
        if len(found)<2:
            for b,y in first.items():
                pairs.setdefault(mask&b,(j,y))
            for k,L in [(3,[mask]),(4,[mask&b for b in first])]:
                if k in found:continue
                z=next(((a,b) for a in L for b in pairs if not a&b),None)
                if z:
                    assert j=={3:27405,4:4125}[k]
                    print("Least endpoint with",16+k,"tests:",j)
                    found.add(k)
        if any((mask & old)==0 for old in first):
            assert found=={3,4} and j==max(T)
            print('Least endpoint with 18 tests:',j)
            return
    raise AssertionError('No pair found')


def main():
    Q,C=enumerate_tests()
    assert len(T)==18 and early<=T
    for R in C:
        if len(R)==2:
            assert set(misses(R,2))<=early
        if len(R)==3 and misses(R,1):
            assert gaps(R,T)
    for tests in [{39,1287,1827,4125},{4125,22737,27405}]:
        U=(T-{13833,1876875})|tests
        assert early<=U
        assert all(gaps(R,U) for R in C if len(R)==3 and misses(R,1))
        print(len(U),sorted(U))
    print('Sufficient:', sorted(T))
    used=set()
    for E,R in finite.items():
        witness(R)
        failed,m,d=failure_pattern(R)
        assert failed==set(E) and max(E)<m and used.isdisjoint(E)
        used.update(E)
    for i,R in enumerate(extra):
        witness(R)
        failed,m,d=failure_pattern(R)
        assert failed and not gaps(R,used)
        assert d%3==0
        assert all((j%3==0)==(i!=0) for j in failed)
        print('Additional row',i,'first failure',min(failed),'period',d)
    # Union here means a union of service patterns at separate residues.
    # It need not be realizable at a single base.
    assert not failure_pattern(extra[1]+extra[2])[0]
    assert len(finite)+len(extra)==len(T)
    print('Pairwise disjoint failure sets:',len(T))
    endpoint(C)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    main()
