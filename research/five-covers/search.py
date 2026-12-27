"""Search for five-prime covers with five pairwise coprime exponent products."""
import argparse
from itertools import product
from math import gcd, isqrt, lcm, prod


def primes_through(limit):
    return [n for n in range(3, limit + 1, 2)
            if all(n % d for d in range(3, isqrt(n) + 1, 2))]


def separating_indices(base, last):
    powers = [base**j for j in range(last + 1)]
    products = {j: prod(powers[j] + 1 - powers[k] for k in range(1, j))
                for j in range(2, last + 1)}
    compatible = {j: {k for k in range(j + 1, last + 1)
                      if gcd(products[j], products[k]) == 1}
                  for j in products}

    def extend(prefix, remaining):
        if len(prefix) == 5:
            return prefix
        for j in sorted(remaining):
            candidates = remaining & compatible[j]
            if len(prefix) + 1 + len(candidates) >= 5:
                result = extend((*prefix, j), candidates)
                if result:
                    return result
        return None

    return extend((), set(products))


def profile(base, prime):
    # A nonzero residue has period dividing prime-1. Residue zero never hits.
    residue = base % prime
    if not residue:
        return (), ()
    powers = [residue]
    while powers[-1] * residue % prime != residue:
        powers.append(powers[-1] * residue % prime)
    first = {value: k for k, value in enumerate(powers, 1)}
    witnesses = tuple(first.get((value + 1) % prime, 0) for value in powers)
    return witnesses, powers


def hits(witnesses, j):
    if not witnesses:
        return False
    k = witnesses[(j - 1) % len(witnesses)]
    return 0 < k < j


def covers(profiles):
    periods = [len(row) for row in profiles]
    return all(any(hits(row, j) for row in profiles)
               for j in range(2, max(periods) + 1 + lcm(*periods)))


def search(max_base, max_prime, last):
    primes = primes_through(max_prime)
    for base in range(2, max_base + 1):
        indices = separating_indices(base, last)
        if not indices:
            continue
        options = {p: profile(base, p)[0] for p in primes if p < base*base-base+1}
        groups = [[p for p, row in options.items() if hits(row, j)] for j in indices]
        for chosen in product(*groups):
            if all(any(hits(options[p], j) for p in chosen) for j in range(2, 20)):
                if covers([options[p] for p in chosen]):
                    yield base, tuple(sorted(chosen)), indices


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-base", type=int, default=1000)
    parser.add_argument("--max-prime", type=int, default=47)
    parser.add_argument("--last-exponent", type=int, default=16)
    args = parser.parse_args()
    for base, primes, indices in search(args.max_base, args.max_prime, args.last_exponent):
        print(base, *primes, *indices, flush=True)
