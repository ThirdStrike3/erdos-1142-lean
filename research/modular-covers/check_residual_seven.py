"""Independent exact check of the cases with a forced witness at exponent 33."""
import csv
import re
from itertools import product
from pathlib import Path

from classify_three_prime import crt, hit, joint, screened


ROOT = Path(__file__).resolve().parent


def read_rows():
    with (ROOT / "finite-7-without-5.csv").open() as stream:
        return {(q, r, m, a) for _, q, r, m, a in
                (tuple(map(int, row.values())) for row in csv.DictReader(stream))}


def check(j, fixed, residues, rows):
    roots = joint(j, 33)
    declaration = (ROOT / "CoverSevenResidualRows.lean").read_text()
    literal = re.search(rf"def residualRows{j} .* := \[([^\]]*)\]", declaration)
    assert literal
    lean_roots = {tuple(map(int, pair)) for pair in re.findall(r"\((\d+), (\d+)\)", literal[1])}
    assert lean_roots == {(p, a) for p, aa in roots.items() for a in aa}

    accepted = rejected = late = 0
    for (p, aa), a, c in product(roots.items(), residues, (3, 5)):
        if p == fixed:
            continue
        for e in aa:
            b = crt(((7, c), (fixed, a), (p, e)))
            ps = (7, fixed, p)
            if screened(b, ps):
                accepted += 1
                q, r = sorted((p, fixed))
                assert (q, r, 7*q*r, b) in rows or (
                    p == 13 and e in (2, 6, 7, 11))
            else:
                rejected += 1
                if all(any(hit(d, b, i) for d in ps)
                       for i in (39, 51, 63, 87, 99, 165, 429)):
                    assert not any(hit(d, b, 4125) for d in ps)
                    late += 1
    return accepted, rejected, late


def main():
    rows = read_rows()
    outcomes = (check(4, 23, (15, 20), rows), check(3, 47, (6, 8), rows))
    assert outcomes == ((32, 296, 8), (8, 256, 0)), outcomes
    print("Exponent-33 certificates agree with the independent period check.")
    print("The 4125 negative control rejects eight cases passing all earlier chosen checks.")


if __name__ == "__main__":
    main()
