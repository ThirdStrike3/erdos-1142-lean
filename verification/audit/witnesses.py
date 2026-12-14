"""Independent small replay of the paper's six fixed bases, without imports
from the companion. Track first eligible powers by a rolling recurrence."""
from math import lcm

rows = [(266, (3,17,23)), (57, (5,11,31)), (89, (7,13,19)),
        (66, (7,23,29)), (1304, (3,17,41)), (127, (5,13,19))]
decoys = [(5,7,41), (3,7,13), (3,5,23), (3,5,13), (5,7,23), (3,7,11)]


def hits(base, primes):
    # One cycle after every positive power residue has appeared.
    assert all(p >= 2 and all(p % d for d in range(2,p)) for p in primes)
    period = lcm(*(p-1 for p in primes))
    previous = {p: base % p for p in primes}
    seen = {p: set() for p in primes}
    for j in range(2, max(primes) + period):
        divisors = set()
        for p in primes:
            seen[p].add(previous[p])
            previous[p] = previous[p] * base % p
            if (previous[p]+1) % p in seen[p]:
                divisors.add(p)
        yield j, divisors


def check():
    # At j=2 there is only k=1. Equality gives a prime difference.
    assert 3**2 + 1 - 3 == 7 and next(hits(3, (7,))) == (2, {7})
    assert 2**2 + 1 - 2 == 3 and next(hits(2, (3,))) == (2, {3})
    # The first later residue cannot serve as an earlier exponent.
    assert next(hits(2, (5,))) == (2, set())
    for (b, ps), decoy in zip(rows, decoys):
        assert b*b + 1 - b > max(ps)
        # Pair classification is an external mathematical input.
        assert b % 15 not in (2,8) and b % 35 not in (3,12,17,33)
        essential = {}
        for j, ds in hits(b, ps):
            assert ds
            if len(ds) == 1:
                essential.setdefault(next(iter(ds)), j)
        assert set(essential) == set(ps)
        assert [n for n, row in rows if set(row).isdisjoint(decoy)] == [b]
        print(b, 'first exponents requiring each prime', essential, 'deletion decoy', decoy)


if __name__ == '__main__':
    check()
