"""Independent standard-library check of the candidate table and controls."""
import re
from itertools import product
from pathlib import Path

from check_optimal_sets import polynomial, prime_factors, resultant


def candidate_primes():
    primes = set()
    for k, l in product(range(1, 6), range(1, 18)):
        value = resultant(polynomial(6, k), polynomial(18, l))
        assert value != 0
        primes.update(prime_factors(abs(value)))
    return primes - {2, 3, 5}


def check_table(expected, table):
    if sorted(expected) != table:
        raise ValueError("Joint candidate table differs from independent resultants")


def main():
    source = Path(__file__).with_name("CoverJoint6_18.lean").read_text()
    match = re.search(r"def jointCandidates6_18 : List Nat := \[([\d, ]+)\]", source)
    assert match
    table = list(map(int, match[1].split(",")))
    expected = candidate_primes()
    check_table(expected, table)
    assert len(table) == 24 and max(table) == 829
    for corrupt in (table[:-1], [*table, 839]):
        try:
            check_table(expected, corrupt)
        except ValueError:
            continue
        raise AssertionError("Corrupted table was accepted")
    print("Independent 85-resultant check passed, including deletion and insertion controls.")


if __name__ == "__main__":
    main()
