"""Exact first failures for at most three primes, with CRT witnesses."""
from cutoff import joint, misses
from math import prod, isqrt
from itertools import combinations
A=((3,2),(7,3),(13,4))
def enumerate_tests():
    queries={2}
    cases=[()]
    for a in A:
        first=misses([a],3)
        assert first==tuple(sorted(gaps((a,), range(2,10)))[:3])
        queries.update(first)
        cases.append((a,))
        for p,x in sorted(set().union(*(joint(*js) for js in combinations(first,2)))):
            if a[0]!=13 and p==a[0]:continue
            R=(a,(p,x))
            missing=misses(R,2)
            assert missing==tuple(sorted(gaps(R, range(2,34)))[:2])
            queries.update(missing)
            cases.append(R)
            if len(missing)<2:continue
            for q,y in joint(*missing):
                if q==p or (a[0]!=13 and q==a[0]):continue
                T=(*R,(q,y))
                queries.update(misses(T,1))
                cases.append(T)
    return queries,cases
def gaps(R,S):
    return {j for j in S if not any((pow(x,j,p)+1)%p==pow(x,k,p)
                  for p,x in R for k in range(1,min(j,p)))}

def witness(R):
    # One base above the modulus suffices for properness.
    m=prod(p for p,x in R)
    assert len({p for p,x in R})==len(R)<=3
    assert all(p>=2 and all(p%d for d in range(2,isqrt(p)+1)) for p,x in R)
    b=m+sum(x*(m//p)*pow(m//p,-1,p) for p,x in R)%m
    assert b>=2 and all(b%p==x and p<b*b-b+1 for p,x in R)
    return b


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    Q,C=enumerate_tests()
    assert Q=={2,3,4,5,6,7,9,11,13,15,18,21,27,30,33,39,42,45,51,63,78,87,99,165,429,4125}
    late={165:((7,3),(23,15),(19381,7854)),
          429:((7,3),(23,15),(79,3)),
          4125:((7,3),(23,15),(251,120))}
    W={}
    for R in C[1:]+[((3,2),(7,2),(17,2)),((13,4),(5,2),(11,3)),((2,1),)]:
        missing=misses(R,1)
        if missing:
            j,=missing
            if j>99:
                assert tuple(sorted(R))==late[j]
            W.setdefault(j,R)
    assert set(W)==Q
    for j,R in sorted(W.items()):
        b=witness(R)
        assert gaps(R,range(2,j+1))=={j}
        print(j,b,*(p for p,x in R))
# Representatives that miss only the indicated test within Q.
isolated={
    2:((17,10),(5,2),(7,2)),
    3:((17,11),(11,2),(7,3)),
    4:((17,10),(11,2),(7,3)),
    5:((17,10),(11,2),(3,2)),
    6:((17,11),(5,2),(13,4)),
    7:((7,2),(23,9),(3,2)),
    9:((17,10),(29,8),(7,3)),
    15:((29,8),(23,13),(7,3)),
    18:((5,2),(71,28),(13,4)),
    33:((37,17),(47,6),(7,3)),
}


def sparse(Q,C):
    T=Q-{27,39,42,45,165}
    assert len(T)==21
    assert set(isolated)<=T
    assert {2,3,4,5,7,9}<=T
    assert all(set(misses(R,2))<=T for R in C if len(R)==2)
    edges=set()
    for R in C[1:]+list(isolated.values()):
        witness(R)
        e=frozenset(gaps(R,Q))
        if e:
            edges.add(e)
        if len(R)==3 and e:
            assert e&T
    for j,R in isolated.items():
        assert gaps(R,Q)=={j}
    assert {j for j in Q if frozenset([j]) in edges}==T-{63}
    assert frozenset([27,63]) in edges and frozenset([39,63]) in edges
    print('Unique minimum within the first-failure set:',sorted(T))


if __name__=='__main__':
    sparse(Q,C)
