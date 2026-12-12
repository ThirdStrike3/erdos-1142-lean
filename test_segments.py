"""Cross-check every block against an independent byte-per-multiplier sieve."""
from pathlib import Path
import unittest

from generate52 import generate
from segments import K, M, START, STOP, WIDTH, sieve


class Segments(unittest.TestCase):
    def test_interval(self):
        self.assertLess(M*(START-1), 2**44)
        self.assertGreaterEqual(M*START, 2**44)
        self.assertLessEqual(M*(STOP-1), 2**52)
        self.assertGreater(M*STOP, 2**52)
        self.assertEqual(divmod(STOP-START, WIDTH), (48, 1920643))

    def test_all_positions(self):
        # Strike arithmetic progressions in absolute coordinates. Pack bytes
        # as binary digits, independent of the Lean tiling algorithm.
        rows = []
        expected = []
        for (p, _, _), live in sieve():
            self.assertLess(2**K+p, M*START)
            inverse = pow(M, -1, p)
            residues = {(inverse * 2**k) % p for k in range(1, K+1)}
            rows.append((p, residues))
            expected.append(live)
        self.assertEqual(len(rows), 31)
        self.assertEqual(len(expected[-1]), 49)
        self.assertFalse(any(expected[-1]))
        for j, start in enumerate(range(START, STOP, WIDTH)):
            size = min(STOP-start, WIDTH)
            raw = bytearray(b'1') * size
            for step, ((p, residues), masks) in enumerate(zip(rows, expected)):
                for r in residues:
                    first = (r-start) % p
                    raw[first::p] = b'0' * len(range(first, size, p))
                if int(raw[::-1], 2) != masks[j]:
                    self.fail(f"segment {j} differs after p={p}")
                if not masks[j]:
                    self.assertTrue(all(stage[j] == 0 for stage in expected[step+1:]))
                    break

    def test_regeneration(self):
        self.assertEqual(Path("Certificate52.lean").read_text(encoding="utf8"),
                         "\n".join(generate())+"\n")

