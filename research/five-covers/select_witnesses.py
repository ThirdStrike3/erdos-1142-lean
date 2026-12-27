"""Strengthen a fixed witness certificate using a stream of search rows."""
import argparse
from pathlib import Path

from lower import minimum_hitting_sets, witness_rows


def select(seed, pool, size):
    retained = {frozenset(primes): (base, primes, indices)
                for base, primes, indices in witness_rows(seed)}
    candidates = {}
    for base, primes, indices in witness_rows(pool):
        candidates.setdefault(frozenset(primes), (base, primes, indices))
    result = minimum_hitting_sets(retained, size)
    if result is None:
        return retained
    _, transversals = result
    # Adding edges cannot introduce smaller transversals.
    while transversals:
        edge = max(candidates, key=lambda e: (sum(e.isdisjoint(t) for t in transversals),
                                             tuple(sorted(e))))
        remaining = frozenset(t for t in transversals if not edge.isdisjoint(t))
        if len(remaining) == len(transversals):
            break
        retained[edge] = candidates[edge]
        transversals = remaining
    return retained


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("seed", type=Path)
    parser.add_argument("pool", type=Path)
    parser.add_argument("--size", type=int, default=6)
    args = parser.parse_args()
    print("# base | five primes | five separating exponents")
    for base, primes, indices in select(args.seed, args.pool, args.size).values():
        print(base, *primes, *indices)
