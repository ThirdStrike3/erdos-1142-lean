"""Estimate leaf and packed-word counts without allocating search tables."""
import argparse
from fractions import Fraction
from math import prod

from plan import interval, rows


def estimate(bit, widths):
    first, stop, product = interval(bit)
    rows_by_prime = rows(bit, first, product, 2000)
    order = sorted((p for p in rows_by_prime if p != 2),
                   key=lambda p: (Fraction(sum(rows_by_prime[p]), p), p))
    for width in widths:
        wheel = [2, *order[:width - 1]]
        stride = prod(wheel)
        leaves = prod(sum(rows_by_prime[p]) for p in wheel)
        words = (stop - first + 64 * stride - 1) // (64 * stride)
        yield width, stride, leaves, words, wheel


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("first_bit", type=int)
    parser.add_argument("last_bit", type=int)
    args = parser.parse_args()
    if not 114 <= args.first_bit <= args.last_bit:
        parser.error("require 114 <= FIRST_BIT <= LAST_BIT")
    print("bit wheel_width stride leaves word_bound wheel")
    for bit in range(args.first_bit, args.last_bit + 1):
        for width, stride, leaves, words, wheel in estimate(bit, (6, 7, 8)):
            print(bit, width, stride, leaves, leaves * words, ",".join(map(str, wheel)))


if __name__ == "__main__":
    main()
