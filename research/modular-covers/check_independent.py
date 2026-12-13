"""Cross-check the cutoff-19 orbit search using modular powers and prime periods."""
from csv import writer
from itertools import combinations
from math import lcm, prod
from pathlib import Path

from check import P, pair, passes
from scout import search


def test_residue(base, ps, stop=None):
    # For p|b, positive powers are all zero. Otherwise p-1 is a
    # period by Fermat, regardless of the actual multiplicative order.
    starts = max(ps)
    period = lcm(*(p-1 for p in ps))
    if stop is None:
        stop = starts + period - 1
    earliest = {}
    for p in ps:
        table = {}
        for k in range(1,p):
            table.setdefault(pow(base,k,p),k)
        earliest[p] = table
    return all(any(earliest[p].get((pow(base,j,p)+1)%p,j)<j for p in ps)
               for j in range(2,stop+1))


def main():
    out = Path(__file__).with_name("cutoff19.csv")
    with out.open("w", newline="") as stream:
        report = writer(stream)
        report.writerow(("p","q","r","modulus","residue","smallest_genuine_base"))
        for ps in combinations(P,3):
            modulus = prod(ps)
            period = lcm(modulus,105)
            for b in range(modulus):
                direct = test_residue(b, ps, 9) and test_residue(b, ps)
                assert direct == passes(b,ps), (b,ps)
                if direct:
                    least = next((a for a in range(b,period+modulus,modulus)
                                  if a >= 5 and not pair(a)), None)
                    if least is not None:
                        report.writerow((*ps,modulus,b,least))
        # Adding 2 cannot improve coverage, because every difference is odd.
    avoided = set(combinations((3,11,13,17,19),3))
    assert all(not test_residue(b, ps, 9) for ps in avoided for b in range(prod(ps)))
    with23=[(ps,b) for ps,b in search(23)]
    assert all(ps == (3,17,23) and test_residue(b,ps) for ps,b in with23)
    expected=(62,248,266,269,386,473,860,998)
    assert sorted(b for _,b in with23) == list(expected)
    assert [b for b in range(1173) if test_residue(b,(3,17,23),9)
            and test_residue(b,(3,17,23))] == list(expected)
    for base, prime in ((2,3),(3,7),(4,13)):
        # Exponent 2 has only witness k=1. The difference equals the divisor.
        assert base*base+1-base == prime
    print("Independent modular-power check agrees on every residue for all 35 odd triples through 19.")
    print("The ten triples avoiding 5 and 7 below 23 all fail the prefix j=2,...,9.")
    print("Verified eight modular classes for (3,17,23).")

if __name__ == '__main__':
    main()
