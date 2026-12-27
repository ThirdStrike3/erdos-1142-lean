"""Search independent prime residues and test the resulting CRT bases."""
import argparse
from functools import cache

from search import covers, hits, primes_through, profile, separating_indices


def search(avoid, max_prime, prefix, max_lifts, limit=None):
    choices = []
    for p in primes_through(max_prime):
        if p in avoid:
            continue
        for b in range(1, p):
            row, _ = profile(b, p)
            mask = sum(1 << (j - 2) for j in range(2, prefix + 1) if hits(row, j))
            if mask:
                choices.append((p, b, row, mask))
    by_bit = [[x for x in choices if x[3] & (1 << i)] for i in range(prefix - 1)]
    checked = set()

    @cache
    def feasible(missing, slots):
        # Overapproximation: repetition of a prime is permitted here.
        if not missing:
            return True
        if slots == 0:
            return False
        bit = min((i for i in range(prefix - 1) if missing & (1 << i)),
                  key=lambda i: len(by_bit[i]))
        return any(feasible(missing & ~mask, slots - 1) for _, _, _, mask in by_bit[bit])

    def extend(missing, used, selected):
        if not missing and len(selected) == 5:
            key = tuple(sorted((p, b) for p, b, _, _ in selected))
            if key in checked:
                return
            checked.add(key)
            if limit is not None and len(checked) > limit:
                raise RuntimeError("CRT candidate limit reached")
            if not covers([row for _, _, row, _ in selected]):
                return
            a, modulus = 0, 1
            for p, b in key:
                a += modulus * ((b - a) * pow(modulus, -1, p) % p)
                modulus *= p
            for lift in range(max_lifts):
                base = a + modulus * lift
                if base < 2 or base*base-base+1 <= max(used):
                    continue
                indices = separating_indices(base, 18)
                if indices:
                    yield base, tuple(sorted(used)), indices
                    break
            return
        slots = 5 - len(selected)
        if not slots or not feasible(missing, slots):
            return
        if missing:
            bit = min((i for i in range(prefix - 1) if missing & (1 << i)),
                      key=lambda i: sum(p not in used for p, _, _, _ in by_bit[i]))
            options = by_bit[bit]
        else:
            options = choices
        for p, b, row, mask in sorted(options, key=lambda x: (-(x[3] & missing).bit_count(), x[:2])):
            if p not in used:
                yield from extend(missing & ~mask, used | {p}, (*selected, (p, b, row, mask)))

    yield from extend((1 << (prefix - 1)) - 1, frozenset(), ())


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("avoid", nargs="*", type=int)
    parser.add_argument("--max-prime", type=int, default=97)
    parser.add_argument("--prefix", type=int, default=24)
    parser.add_argument("--max-lifts", type=int, default=12)
    parser.add_argument("--limit", type=int)
    args = parser.parse_args()
    result = next(search(set(args.avoid), args.max_prime, args.prefix, args.max_lifts, args.limit), None)
    if result is None:
        print("No witness with these parameters")
    else:
        base, primes, indices = result
        print(base, *primes, *indices)
