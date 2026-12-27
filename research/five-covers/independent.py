"""Independent checks of the eleven-prime upper bound and finite hitting sets."""
from importlib.util import module_from_spec, spec_from_file_location
from itertools import combinations, product
from pathlib import Path

HERE = Path(__file__).resolve().parent
SPEC = spec_from_file_location("four_cover_independent", HERE.parent / "four-covers" / "independent.py")
FOUR = module_from_spec(SPEC)
SPEC.loader.exec_module(FOUR)

EXPS = (3, 4, 5, 6, 7)
TARGET = {3, 5, 7, 11, 13, 17, 19, 23, 41, 59, 67}


def potential_shared_primes(pairs):
    for j, h in pairs:
        for k, t in product(range(1, j), range(1, h)):
            constant = FOUR.constant(j, k, h, t)
            for p in FOUR.factors(constant):
                if any((pow(b, j, p) + 1 - pow(b, k, p)) % p == 0
                       and (pow(b, h, p) + 1 - pow(b, t, p)) % p == 0
                       for b in range(p)):
                    yield p


def main():
    assert set(potential_shared_primes((2, j) for j in EXPS)) <= {3, 7}
    overlap = set(potential_shared_primes(combinations(EXPS, 2)))
    assert overlap | {3, 7} == TARGET
    print("Independent elimination and direct residue check:", sorted(TARGET))

    edges = [set(map(int, line.split()[1:6]))
             for line in (HERE / "strengthened.txt").read_text().splitlines()
             if line and not line.startswith("#")]
    support = sorted(set().union(*edges))
    assert len(support) >= 6
    for size, expected in ((5, []), (6, [(3, 7, 11, 13, 17, 19)])):
        hits = [row for row in combinations(support, size)
                if all(not edge.isdisjoint(row) for edge in edges)]
        assert hits == expected
        print("Direct subset enumeration:", size, hits)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions to check the certificates")
    main()
