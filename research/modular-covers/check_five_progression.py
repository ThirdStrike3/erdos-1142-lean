"""Independently replay all candidate residues, with threshold controls."""
import re
from math import lcm
from pathlib import Path


def declared(name, file):
    pattern = rf"def {name} : .* := \[([^\n]*)\]"
    source = Path(__file__).with_name(file).read_text()
    return re.search(pattern, source)[1]


def direct_scan(p):
    """Scan the prefix and a full tail period using rolling powers."""
    residues = set()
    end = p + lcm(12, p - 1)
    for a in range(p):
        if p == 7 and a in (3, 5):
            continue
        power = a
        attained = set()
        for j in range(1, end):
            if j % 12 == 6 and (power + 1) % p not in attained:
                break
            attained.add(power)
            power = power * a % p
        else:
            residues.add((p, a))
    return residues


def proper_hit(b, p, j, k):
    d = b**j + 1 - b**k
    return 0 < k < j and p < d and d % p == 0


def main():
    primes = list(map(int, declared("jointCandidates6_18", "CoverJoint6_18.lean").split(",")))
    rows = set(tuple(map(int, row)) for row in re.findall(
        r"\((\d+), (\d+)\)", declared("fiveAuxiliaryRows", "CoverFiveAuxiliary.lean")))
    independent = set().union(*(direct_scan(p) for p in primes))
    assert rows == independent and len(rows) == 22
    for p, a in rows:
        b = a if a >= 5 else a + p
        for j in range(6, 6 + lcm(12, p-1), 12):
            assert any(proper_hit(b, p, j, k) for k in range(1, j))
    assert (7, 2) in rows and (7, 3) not in rows
    assert not proper_hit(9, 7, 6, 7)  # Valid congruence, ineligible exponent.
    assert not proper_hit(3, 7, 2, 1)  # Equality with the divisor.
    assert proper_hit(9, 7, 6, 1)
    print("Independent progression check passed for 24 primes and 22 surviving rows, with eligibility and equality controls.")


if __name__ == "__main__":
    main()
