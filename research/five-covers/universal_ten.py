"""Universal ten-prime certificate. Requires Python 3.10+ with assertions."""
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, product

from upper import K, common_roots, polynomial, prime_divisors, resultant

TARGET = {3, 5, 7, 11, 13, 17, 19, 23, 41, 59}
TESTS = K + (23, 24, 25, 33, 126)


def check_reserved_prime():
    # Reduce modulo X^2-X+1 in the basis 1,X. Norm(a+bX) = a^2+ab+b^2.
    powers = [(1, 0)]
    for _ in range(max(TESTS)):
        a, b = powers[-1]
        powers.append((-b, a+b))
    assert set(K) <= set(TESTS)
    for j in TESTS:
        for k in range(1, j):
            a = powers[j][0] + 1 - powers[k][0]
            b = powers[j][1] - powers[k][1]
            assert prime_divisors(a*a + a*b + b*b) <= TARGET | {2}


def candidates():
    roots = set()
    for j, h in combinations(K, 2):
        for k, t in product(range(1, j), range(1, h)):
            f, g = polynomial(j, k), polynomial(h, t)
            for p in prime_divisors(resultant(f, g)) - TARGET - {2}:
                roots.update((p, x) for x in common_roots(f, g, p))
    return sorted(roots)


def signature(p, x):
    powers = [pow(x, k, p) for k in range(1, max(TESTS)+1)]
    return {j for j in TESTS if (powers[j-1] + 1) % p in powers[:j-1]}


def check(rows):
    # Four slots. First show that three primes serving multiple indices cannot
    # cover all but one index. Track possible unions by distinct primes.
    groups = defaultdict(list)
    masks = {}
    for key, sig in rows.items():
        m = sum(1 << i for i, j in enumerate(K) if j in sig)
        assert m.bit_count() >= 2
        groups[key[0]].append(m)
        masks[key] = m
    unions = [{0}, set(), set(), set()]
    for p in sorted(groups):
        for n in (3, 2, 1):
            unions[n].update(u | v for u in unions[n-1] for v in groups[p])
    maxima = [max(map(int.bit_count, level)) for level in unions]
    print("Maximum indices covered with 0 through 3 distinct primes:", maxima)
    assert all(h + 4 - n < len(K) for n, h in enumerate(maxima))

    @cache
    def choices(needed):
        return [key for key, m in masks.items() if m & needed == needed]

    def visit(missing, chosen):
        if len(chosen) == 4:
            if not missing:
                yield tuple(sorted(chosen))
            return
        assert missing
        bit = min((1 << i for i in range(len(K)) if missing >> i & 1),
                  key=lambda b: len(choices(b)))
        for key in choices(missing if len(chosen) == 3 else bit):
            if all(key[0] != p for p, _ in chosen):
                yield from visit(missing & ~masks[key], chosen + [key])

    survivors = set(visit((1 << len(K)) - 1, []))
    failures = Counter()
    for keys in survivors:
        missed = set(TESTS).difference(*(rows[key] for key in keys))
        assert missed, keys
        failures[min(missed)] += 1
    print("Distinct four-residue assignments covering K:", len(survivors))
    print("First missed exponent and frequency:", sorted(failures.items()))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions to check the certificate")
    check_reserved_prime()
    check({key: signature(*key) for key in candidates()})
    print("Universal set:", sorted(TARGET))
