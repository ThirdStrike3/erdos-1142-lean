"""Independent checks for the even and consecutive representation counts."""
from math import isqrt
from pathlib import Path
import re
import unittest

ROOT = Path(__file__).resolve().parent


def counts(limit):
    # Count by adding powers to primes, independently of the Lean subtraction.
    prime = bytearray([1]) * (limit + 1)
    prime[:2] = bytes(2)
    for p in range(2, isqrt(limit) + 1):
        if prime[p]:
            prime[p*p::p] = bytes(len(range(p*p, limit+1, p)))
    out = [0] * (limit + 1)
    for p in range(2, limit):
        if prime[p]:
            x = 1
            while p+x <= limit:
                out[p+x] += 1
                x *= 2
    return out


class EvenCounts(unittest.TestCase):
    def test_adjacent(self):
        a = counts(65539)
        self.assertEqual([n for n in range(2, len(a), 2) if a[n] == 2],
                         [4, 6, 18, 258, 65538])
        self.assertEqual([n for n in range(1, len(a)-1) if a[n] == a[n+1] == 2],
                         [6, 257])
        self.assertTrue(all(a[n] <= 2 for n in range(1, len(a)-1) if a[n] == a[n+1]))
        self.assertEqual(a[65537:65540], [3, 2, 5])

    def test_proper_factors(self):
        source = (ROOT / "EvenCounts.lean").read_text(encoding="utf8")
        rows = re.findall(r"show (\d+) ∣ 2\^\(2\^(\d+) : Nat\)\+1", source)
        self.assertEqual([int(i) for _, i in rows], list(range(5, 20)))
        for d, i in rows:
            factor, k = int(d), 1 << int(i)
            self.assertTrue(1 < factor and factor.bit_length() <= k)
            self.assertEqual(pow(2, k, factor), factor-1)
