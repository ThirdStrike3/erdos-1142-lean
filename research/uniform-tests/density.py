"""Natural densities from the three-prime classification, by two methods."""
from ast import literal_eval
from fractions import Fraction
from functools import cache
from math import prod
from pathlib import Path
import sys

ROOT = Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).resolve().parents[1]/'modular-covers'


def table(file, name):
    data = (ROOT/file).read_text(encoding='utf8').split('def '+name+' :',1)[1]
    return literal_eval(data.split(':=',1)[1].split(']',1)[0]+']')


def clauses():
    # Each dictionary is an intersection of allowed residue conditions.
    yield {5:(2,3), 3:(2,)}
    yield {5:(2,3), 7:(3,5)}
    aux = table('CoverFiveAuxiliary.lean', 'fiveAuxiliaryRows')
    for p in sorted({p for p,x in aux}):
        yield {5:(2,3), p:tuple(x for q,x in aux if q==p)}
    yield {7:(3,5),13:(2,6,7,11)}
    for r,file,name in ((7,'CoverSevenFinite.lean','sevenFiniteRows'),
                        (3,'CoverWithout57Rows.lean','without57Rows')):
        rows = table(file,name)
        for p,q in sorted({(p,q) for p,q,m,x in rows}):
            residues = {x for a,b,m,x in rows if (p,q)==(a,b) and m==p*q*r}
            box = {t:tuple(sorted({x%t for x in residues})) for t in (r,p,q)}
            assert all(0 <= x < r*p*q for x in residues)
            assert len(residues) == sum((p,q)==(a,b) for a,b,m,x in rows)
            groups = {}
            for y in box[p]:
                zs = tuple(sorted({x%q for x in residues if x%p==y}))
                groups.setdefault(zs,[]).append(y)
            assert len(residues) == len(box[r])*sum(len(zs)*len(ys) for zs,ys in groups.items())
            for zs,ys in groups.items():
                yield {r:box[r],p:tuple(ys),q:zs}


def inclusion(boxes, selected=None):
    # Measure of union intersected with the current constraints.
    if selected is None:
        selected = {}
    total = Fraction()
    for i, box in enumerate(boxes):
        inter = selected.copy()
        for p, xs in box.items():
            inter[p] = set(xs).intersection(inter.get(p,xs))
        if all(inter.values()):
            total += prod(Fraction(len(xs),p) for p,xs in inter.items())
            total -= inclusion(boxes[i+1:],inter)
    return total


def partition(boxes):
    primes = sorted(set().union(*boxes))
    @cache
    def count(i, live):
        if not live:
            return Fraction(0)
        if i==len(primes):
            return Fraction(1)
        p = primes[i]
        return sum(count(i+1,tuple(j for j in live if p not in boxes[j]
                                   or x in boxes[j][p])) for x in range(p))/p
    return count(0,tuple(range(len(boxes))))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    boxes = list(clauses())
    for sub in (boxes[:2],boxes):
        a = partition(sub)
        assert a == inclusion(sub)
        print(len(sub),a,float(a))
    print('Exactly three',partition(boxes)-partition(boxes[:2]))
