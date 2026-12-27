"""Optimize a five-exponent pigeonhole certificate for an upper bound."""
from itertools import combinations, product

from upper import K, common_roots, polynomial, prime_divisors, resultant


def main():
    blocked = {3, 7}
    for j in K:
        for k in range(1, j):
            assert prime_divisors(resultant(polynomial(2, 1), polynomial(j, k))) <= blocked | {2}

    shared = {}
    for j, h in combinations(sorted(K), 2):
        primes = set()
        for k, t in product(range(1, j), range(1, h)):
            f, g = polynomial(j, k), polynomial(h, t)
            for p in prime_divisors(resultant(f, g)) - blocked - {2}:
                if p not in primes and common_roots(f, g, p):
                    primes.add(p)
        shared[j, h] = primes
    best = min(
        (len(hitting), exponents, sorted(hitting))
        for exponents in combinations(sorted(K), 5)
        for hitting in [blocked.union(*(shared[pair] for pair in combinations(exponents, 2)))]
    )
    size, exponents, hitting = best
    print("Exponents:", *exponents)
    print("Universal hitting set:", *hitting)
    print("Upper bound:", size)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions to check the resultants")
    main()
