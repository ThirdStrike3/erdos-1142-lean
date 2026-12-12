"""Check the 67 force step and independently sieve the new multiplier band."""
from math import gcd
from pathlib import Path
import unittest

from generate64 import select_rows
from generate77 import BAND, FORCE_BITS, Q, force_code, generate
from segments import WIDTH


class Extension77(unittest.TestCase):
    def test_force_table_and_negative_controls(self):
        code = force_code()
        # Compute the discrete logarithms by successive modular doubling.
        exponents = {}
        residue = 1
        for k in range(1, 67):
            residue = (residue + residue) % 67
            self.assertNotIn(residue, exponents)
            exponents[residue] = k
        self.assertEqual(set(exponents), set(range(1, 67)))
        self.assertEqual((Q, FORCE_BITS), (67, 7))
        fields = []
        for _ in range(67):
            code, field = divmod(code, 128)
            fields.append(field)
        self.assertEqual(code, 0)
        self.assertEqual(fields, [0] + [exponents[r] for r in range(1, 67)])
        self.assertEqual({r: k for r, k in exponents.items() if k >= 64},
                         {17: 64, 34: 65, 1: 66})
        self.assertEqual({r for r, k in exponents.items() if fields[r] % 64 != k},
                         {1, 17, 34})
        # At equality the last residue matches, but subtracting the power gives 67.
        self.assertEqual(BAND.lo % 67, 1)
        self.assertEqual(BAND.lo - 2**fields[1], 67)

    def test_endpoints(self):
        band = BAND
        self.assertEqual((band.lo, band.hi, band.k), (2**66 + 67, 2**77, 63))
        self.assertEqual(band.m, 8_341_388_245_905 * 67)
        self.assertEqual(gcd(8_341_388_245_905, 67), 1)
        self.assertEqual((band.first, band.stop), (132_029, 270_393_675))
        self.assertLessEqual(band.m * (band.first - 1), band.lo)
        self.assertLess(band.lo, band.m * band.first)
        self.assertLessEqual(band.m * (band.stop - 1), band.hi)
        self.assertLess(band.hi, band.m * band.stop)
        self.assertEqual(WIDTH, 2**21)
        cursor = band.first
        for count, (a, b) in enumerate(band.blocks(), 1):
            self.assertEqual(a, cursor)
            self.assertEqual(b, min(a + WIDTH, band.stop))
            self.assertGreater(b, a)
            cursor = b
        self.assertEqual(cursor, band.stop)
        self.assertEqual(count, 129)
        self.assertEqual(b - a, 1_826_190)

    def test_independent_sieve_and_regeneration(self):
        band = BAND
        filters = select_rows(band)
        self.assertEqual((len(filters), filters[-1][0]), (34, 271))
        self.assertEqual(Path("Certificate77.lean").read_bytes(),
                         "\n".join(generate(filters)).encode())

        # Use only the moduli, rebuilding forbidden classes by modular inversion.
        classes = []
        for p, _, _ in filters:
            self.assertLess(2**band.k + p, band.m * band.first)
            inverse = pow(band.m, -1, p)
            residues = {(inverse * 2**k) % p for k in range(1, band.k + 1)}
            classes.append((p, residues))

        # Strike arithmetic progressions in one bytearray at a time.
        # Without the last filter exactly one multiplier must survive.
        before_last = 0
        for a, b in band.blocks():
            size = b - a
            live = bytearray(b"\x01") * size
            for step, (p, residues) in enumerate(classes, 1):
                for r in residues:
                    offset = (r - a) % p
                    live[offset::p] = bytes(len(range(offset, size, p)))
                if step == len(classes) - 1 and 1 in live:
                    before_last += live.count(1)
                    self.assertEqual(a + live.index(1), 57_519_301)
                if 1 not in live:
                    break
            else:
                self.fail(f"survivor at multiplier {a + live.index(1)}")
        self.assertEqual(before_last, 1)
