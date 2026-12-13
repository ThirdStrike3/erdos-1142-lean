"""Complete finite check of the branch avoiding both 5 and 7."""
from itertools import product
from math import lcm
from pathlib import Path
import re
from check_optimal_sets import polynomial, prime_factors, resultant

def hit(base,j,p):
    return any((pow(base,j,p)+1-pow(base,k,p))%p==0 for k in range(1,j))

def covers(base, qs):
    table={}
    for p in qs:
        earliest = {}
        for k in range(1,p):
            earliest.setdefault(pow(base,k,p),k)
        table[p]=earliest
    return all(any(table[p].get((pow(base,j,p)+1)%p,j)<j for p in qs)
               for j in range(2,max(qs)+lcm(*(p-1 for p in qs))))

def main():
    failed_pairs = set()
    for base in range(17):
        failures = [j for j in range(3,10,2) if not hit(base,j,17)]
        assert len(failures) >= 2
        failed_pairs.add(tuple(failures[:2]))
    assert failed_pairs == {(3,5),(3,7),(3,9),(5,9)}
    possibles=set()
    for j,h in sorted(failed_pairs):
        for k,l in product(range(1,j),range(1,h)):
            possibles.update(prime_factors(abs(resultant(polynomial(j,k),polynomial(h,l)))))
    possibles-={2,3,5,7,17}
    assert possibles=={11,19,23,29,41,47,53,71}

    actual={}
    for p in sorted(possibles):
        rs=[b for b in range(51*p) if covers(b,(3,17,p))]
        if rs:
            assert all(b%3 == 2 for b in rs)
            actual[p]=rs
        # b=2,3,4 have no proper-divisor witness at j=2.
        # For b=5,..,8 the large-prime bound can fail, so check those directly.
        for b in range(5,9):
            if b in rs:
                assert b*b-b+1>p
    assert actual == {23:[62,248,266,269,386,473,860,998], 41:[197,743,1304,1727]}
    assert min(actual[23])**2-min(actual[23])+1 > 23
    assert min(actual[41])**2-min(actual[41])+1 > 41
    source = Path(__file__).with_name("CoverWithout57Rows.lean").read_text()
    literal = re.search(r"def without57Rows .* := \[([^\]]*)\]", source)
    assert literal
    declared = [tuple(map(int, row.split(","))) for row in
                re.findall(r"\((\d+, \d+, \d+, \d+)\)", literal[1])]
    expected = {(17, p, 51*p, b) for p, rs in actual.items() for b in rs}
    assert len(declared) == len(expected) and set(declared) == expected
    for p, rs in actual.items():
        print((3,17,p),51*p,rs)
    print("Eight possible third primes reduced to exactly two.")

if __name__ == '__main__':
    main()
