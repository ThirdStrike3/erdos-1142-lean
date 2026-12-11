"""Independently verify the post-2^52 bands using one bytearray per block."""
from math import gcd, isqrt
from pathlib import Path
import unittest

from generate64 import BANDS, generate, select_rows
from generate66 import BAND as BAND66, generate as generate66
from segments import WIDTH


class Extension64(unittest.TestCase):
    def test_boundaries_and_critical_primes(self):
        m = 43_730_115
        lo = 2**52 + 53
        self.assertEqual(2**52 // m, lo // m)
        params = (
            (53, 2**58 + 59, 2317696095, 1943137, 124360730, 51),
            (59, 2**60 + 61, 136744069605, 2107809, 8431236, 57),
            (61, 2**64, 8341388245905, 138217, 2211472, 59),
        )
        self.assertEqual(len(BANDS), len(params))
        self.assertEqual(WIDTH, 2**21)
        for band, (q, hi, product, first, stop, k) in zip(BANDS, params):
            with self.subTest(q=q):
                self.assertTrue(all(q % d for d in range(2, isqrt(q) + 1)))
                self.assertEqual(gcd(m, q), 1)
                self.assertEqual({2**e % q for e in range(1, q)}, set(range(1, q)))
                self.assertEqual(lo, 2**(q - 1) + q)
                m *= q
                self.assertEqual((band.q, band.lo, band.hi, band.m, band.k),
                                 (q, lo, hi, m, k))
                self.assertEqual((band.m, band.first, band.stop), (product, first, stop))
                self.assertLessEqual(m * (first - 1), band.lo)
                self.assertLess(band.lo, m * first)
                self.assertLessEqual(m * (stop - 1), hi)
                self.assertLess(hi, m * stop)
                cursor = first
                for a, b in band.blocks():
                    self.assertEqual(a, cursor)
                    self.assertEqual(b, min(stop, a + WIDTH))
                    self.assertGreater(b, a)
                    cursor = b
                self.assertEqual(cursor, stop)
                lo = hi

    def test_independent_sieve_and_regeneration(self):
        for band in BANDS:
            with self.subTest(q=band.q):
                filters = select_rows(band)
                path = Path(f"Certificate{band.q}.lean")
                self.assertEqual(path.read_bytes(), "\n".join(generate(band, filters)).encode())

                self.check_empty_blocks(band, filters)

    def test_next_threshold(self):
        band = BAND66
        self.assertEqual(band.lo, BANDS[-1].hi)
        self.assertEqual(band.hi, 2**66 + 67)
        self.assertEqual((band.m, band.first, band.stop, band.k),
                         (8341388245905, 2211472, 8845887, 63))
        self.assertLessEqual(band.m * (band.first - 1), band.lo)
        self.assertLess(band.lo, band.m * band.first)
        self.assertLessEqual(band.m * (band.stop - 1), band.hi)
        self.assertLess(band.hi, band.m * band.stop)
        self.assertEqual(list(band.blocks()), [
            (2211472, 4308624), (4308624, 6405776),
            (6405776, 8502928), (8502928, 8845887),
        ])
        filters = select_rows(band)
        self.assertEqual(Path("Certificate66.lean").read_bytes(),
                         "\n".join(generate66(filters)).encode())
        self.check_empty_blocks(band, filters)

    def check_empty_blocks(self, band, filters):
        # Use only the selected moduli. Recompute the forbidden residues
        # using inverses, then strike progressions in absolute coordinates.
        # Space for live positions is O(WIDTH), even across many blocks.
        classes = []
        for p, _, _ in filters:
            self.assertLess(2**band.k + p, band.m * band.first)
            inverse = pow(band.m, -1, p)
            residues = {(inverse * 2**e) % p for e in range(1, band.k + 1)}
            classes.append((p, residues))
        last_needed = False
        for a, b in band.blocks():
            size = b - a
            live = bytearray(b"\x01") * size
            for step, (p, residues) in enumerate(classes, 1):
                for r in residues:
                    offset = (r - a) % p
                    live[offset::p] = bytes(len(range(offset, size, p)))
                if 1 not in live:
                    last_needed |= step == len(classes)
                    break
            else:
                self.fail(f"survivor at multiplier {a + live.index(1)}")
        self.assertTrue(last_needed)
