"""Check the size-ten lower bound independently of lower.py and search.py."""
from itertools import combinations
from math import gcd, isqrt, lcm
from pathlib import Path

HERE = Path(__file__).resolve().parent
EXAMPLE = {29, 31, 37, 59, 61, 71, 79, 83, 127, 139}


def check_cover(b, primes, indices):
    assert b >= 2 and len(primes) == len(indices) == 5 and min(indices) >= 2
    assert max(primes) < b*b - b + 1
    # Check individual cross-differences, without forming the five products.
    differences = [[b**j + 1 - b**k for k in range(1, j)] for j in indices]
    for left, right in combinations(differences, 2):
        assert all(gcd(x, y) == 1 for x in left for y in right)

    # At step j, seen[p] contains precisely the residues for 1 <= k < j.
    # Once the sets have stabilized, a simultaneous return of the powers
    # suffices. Compute periods by repeated multiplication.
    orders = []
    for p in primes:
        assert p > 2 and all(p % d for d in range(2, isqrt(p) + 1))
        assert b % p
        v, order = b % p, 1
        while v != 1:
            v = v * b % p
            order += 1
        orders.append(order)
    powers = {p: b % p for p in primes}
    seen = {p: set() for p in primes}
    for j in range(2, max(orders) + lcm(*orders) + 1):
        hit = False
        for p in primes:
            seen[p].add(powers[p])
            powers[p] = powers[p] * b % p
            hit |= (powers[p] + 1) % p in seen[p]
        assert hit, (b, j)


def can_hit(edges, limit):
    """Branch on including or excluding a prime of maximum frequency."""
    masks = {p: sum(1 << i for i, edge in enumerate(edges) if p in edge)
             for p in set().union(*edges)}

    def visit(missing, available, left):
        if not missing:
            return True
        if not left:
            return False
        ranked = sorted(((masks[p] & missing).bit_count(), p) for p in available)
        if sum(count for count, _ in ranked[-left:]) < missing.bit_count():
            return False
        # Greedily pack residual edges disjoint on the available primes.
        pool = missing
        for _ in range(left):
            if not pool:
                break
            edge = edges[(pool & -pool).bit_length() - 1] & available
            if not edge:
                return False
            for p in edge:
                pool &= ~masks[p]
        if pool:
            return False
        p = ranked[-1][1]
        rest = available - {p}
        return visit(missing & ~masks[p], rest, left - 1) or visit(missing, rest, left)

    return visit((1 << len(edges)) - 1, set(masks), limit)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions to check the certificates")
    edges = []
    for name in ("strengthened.txt", "additional.txt"):
        for line in (HERE / name).read_text().splitlines():
            if not line or line.startswith("#"):
                continue
            data = list(map(int, line.split()))
            assert len(data) == 11
            edge = frozenset(data[1:6])
            check_cover(data[0], edge, set(data[6:]))
            edges.append(edge)
    assert len(set(edges)) == len(edges) == 95
    print("Verified 95 distinct genuine five-prime covers")
    assert not can_hit(edges, 9)
    assert len(EXAMPLE) == 10 and all(EXAMPLE & e for e in edges)
    print("Minimum for this finite family: 10")
    print("Example for the finite family:", sorted(EXAMPLE))
