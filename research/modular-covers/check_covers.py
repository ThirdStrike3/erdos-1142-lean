"""Independent modular-orbit test of the checked cover tables."""
from collections import Counter
from itertools import combinations
from math import lcm, prod
from pathlib import Path
import re


def orbit(base, prime):
    # The sequence starts at exponent 1, including the zero orbit.
    values = [base % prime]
    while (nxt := values[-1] * base % prime) not in values:
        values.append(nxt)
    assert nxt == values[0]
    return values


def passes(base, primes):
    orbits = [(p, orbit(base, p)) for p in primes]
    longest = max(len(xs) for _, xs in orbits)
    period = lcm(*(len(xs) for _, xs in orbits))
    for j in range(2, longest + period + 1):
        if not any((xs[(j - 1) % len(xs)] + 1) % p in xs[:j - 1]
                   for p, xs in orbits):
            return False
    return True


def pair35(b):
    return b % 15 in (2, 8)


def pair57(b):
    return b % 35 in (3, 12, 17, 33)


def proper(base, j, primes):
    return any(d > p and d % p == 0 for p in primes
               for k in range(1, j) if (d := base**j + 1 - base**k))


def main():
    src = Path(__file__).with_name("CoverFamilies.lean").read_text()
    claimed = {}
    for key, name in [((5, 7, 13), '5713'), ((5, 11, 13), '51113'),
                      ((7, 11, 13), '71113')]:
        match = re.search(rf"^def Extra{name} := \[([\d, ]+)\]$", src, re.M)
        assert match
        claimed[key] = {int(x) for x in match[1].split(",")}

    for qs, expected in [((3, 5), pair35), ((5, 7), pair57)]:
        assert all(passes(b, qs) == expected(b) for b in range(prod(qs)))

    mods = {}
    for qs in combinations((3, 5, 7, 11, 13), 3):
        modulus = prod(qs)
        extra = set()
        for b in range(modulus):
            if passes(b, qs):
                if ({3, 5} <= set(qs) and pair35(b)
                        or {5, 7} <= set(qs) and pair57(b)):
                    continue
                extra.add(b)
        assert extra == claimed.get(qs, set()), (qs, extra)
        if extra:
            mods[qs] = modulus
            print(qs, modulus, sorted(extra))

    distinct = Counter()
    for b in range(lcm(15, 35, *mods.values())):
        if pair35(b) or pair57(b):
            continue
        available = tuple(qs for qs, mod in mods.items() if b % mod in claimed[qs])
        if available:
            distinct[available] += 1
    assert sum(distinct.values()) == 416
    assert Counter({len(k): sum(v for ks, v in distinct.items() if len(ks) == len(k))
                    for k in distinct}) == {1: 352, 2: 64}
    for ps, n in sorted(distinct.items()):
        print(ps, n)

    # At these exponents divisibility alone accepts an improper witness.
    assert passes(2, (3, 5)) and not proper(2, 2, (3, 5)) and not proper(2, 3, (3, 5))
    assert passes(3, (5, 7)) and not proper(3, 2, (5, 7))
    assert 4**2 + 1 - 4 == 13 and not proper(4, 2, (7, 11, 13))
    assert not passes(5, (3, 7, 11))


if __name__ == "__main__":
    main()
