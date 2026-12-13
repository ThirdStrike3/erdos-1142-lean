"""Derive an independent CRT plan from modular inverses using Python integers."""
import argparse
from math import isqrt, prod


def primes(stop):
    return [q for q in range(2, stop + 1)
            if all(q % d for d in range(2, isqrt(q) + 1))]


def forced(lower):
    # Nonzero powers occur q-1 times if 2 generates the units mod q.
    return prod(q for q in primes(lower.bit_length())
                if lower >= 2**(q - 1) + q
                and {pow(2, e, q) for e in range(1, q)} == set(range(1, q)))


def interval(bit, skip=0, span=0):
    lower, upper = 2**bit, 2**(bit + 1)
    m = forced(lower)
    first_candidate = (lower // m + 1) * m
    m = forced(first_candidate - 1)
    first, stop = lower // m + 1, upper // m + 1
    if skip or span:
        if not 0 <= skip < stop - first or not 0 < span <= stop - first - skip:
            raise ValueError("invalid multiplier slice")
        first += skip
        stop = first + span
    return first, stop, m


def rows(bit, first, m, cap):
    result = {}
    for p in primes(cap):
        if m % p:
            inv = pow(m, -1, p)
            forbidden = {(pow(2, e, p) * inv) % p
                         for e in range(1, bit + 1) if 2**e + p < m * first}
            result[p] = tuple(int(r not in forbidden) for r in range(p))
    return result


def plan(bit, skip, span, cap):
    first, stop, m = interval(bit, skip, span)
    table = rows(bit, first, m, cap)
    wheel = (2, 131, 139, 149, 163, 197)
    if bit >= 121:
        wheel += (179,)
    if 131 not in table:
        wheel = tuple(181 if p == 131 else p for p in wheel)
    stride = prod(wheel)
    columns = []
    for p in wheel:
        pp = stride // p
        columns.append([(r * pp * pow(pp, -1, p)) % stride
                        for r, keep in enumerate(table.pop(p)) if keep])
    order = sorted(table, key=lambda p: (sum(table[p]) / p, p))
    return first, stop, stride, columns, [(p, table[p]) for p in order]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bit", type=int, choices=range(114, 132))
    parser.add_argument("--skip", type=int, default=0)
    parser.add_argument("--span", type=int, default=0)
    parser.add_argument("--cap", type=int, default=2000, choices=(200, 467, 2000))
    args = parser.parse_args()
    first, stop, stride, columns, filters = plan(args.bit, args.skip, args.span, args.cap)
    print(first, stop, stride, len(columns), len(filters))
    for column in columns:
        print(len(column), *column)
    for p, keep in filters:
        print(p, "".join(map(str, keep)))


if __name__ == "__main__":
    main()
