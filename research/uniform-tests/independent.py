"""Recover the density conditions without reading any classification table."""
from cutoff import joint, misses, root
import density
from itertools import combinations, product
from density import partition, clauses
from fractions import Fraction


def patterns():
    # A variable anchor can use any prime divisor of F_{2,1}.
    # A single remaining miss j can use any prime divisor of F_{j,1}.
    for a in ((3,2),(7,3),(13,4)):
        fixed=() if a[0]==13 else (a,)
        for js in combinations(misses([a],3),2):
            for p,x in joint(*js):
                if fixed and p==a[0]:
                    continue
                R=(a,(p,x))
                left=misses(R,2)
                if len(left)<2:
                    yield fixed+((p,x),)
                    continue
                for q,y in joint(*left):
                    if q==p or (fixed and q==a[0]):
                        continue
                    if not misses(R+((q,y),),1):
                        yield fixed+((p,x),(q,y))


def expand(boxes):
    return {frozenset(zip(box,values)) for box in boxes
            for values in product(*box.values())}


def minimal(rows):
    return {r for r in rows if not any(t<r for t in rows)}


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    records=minimal({frozenset(r) for r in patterns()})
    boxes=[{p:tuple(sorted({x,pow(x,-1,p)})) for p,x in sorted(row)}
           for row in sorted(records,key=sorted)]
    print(len(boxes), 'patterns up to inversion')
    a=partition(boxes)
    print(a,flush=True)
    assert a==Fraction(406915131250481442,953024515562184065)
    density.ROOT=root/"modular-covers"
    old=minimal(expand(clauses()))
    new=minimal(expand(boxes))
    print(len(old),len(new),'minimal residue conditions')
    assert new==old,(new-old,old-new)

    from math import prod
    support=sorted({p for row in new for p,x in row})
    print(support,prod(support))
    assert len(new)==134 and len(records)==26
    for p in support:
        r=next(r for r in new if p in dict(r))
        assert not any(t <= frozenset((q,x) for q,x in r if q!=p) for t in new)
