"""Check published term tables, interval boundaries and packed witness generation."""
import ast
import re
import unittest

from generate_listed import ENDS, ROOT, band, groups, modules, witness
from power_search import classify


class Listed(unittest.TestCase):
    def test_tables(self):
        for b, count, last in [(4, 100, 5833497), (5, 66, 7726572)]:
            text = (ROOT / f"Base{b}Terms.lean").read_text(encoding="utf8")
            xs = ast.literal_eval(text.split("Nat := ")[1].splitlines()[0])
            self.assertEqual(xs, sorted(set(xs)))
            self.assertEqual((len(xs), xs[-1]), (count, last))
            self.assertTrue(all(classify(b, n) == 2 for n in xs))
            self.assertIn(band(b, 0, set(xs)), (ROOT / f"Base{b}To{ENDS[b]-3}.lean").read_text(encoding="utf8"))

    def test_coverage(self):
        lake = (ROOT / "lakefile.toml").read_text()
        for name in modules():
            self.assertIn(f'"{name}"', lake)
        for b, e in ENDS.items():
            cursor = b+1
            for start, end in groups(e):
                text = (ROOT / f"Base{b}To{end}.lean").read_text(encoding="utf8")
                ranges = re.findall(rf"theorem complete : Band {b} (\d+) (\d+) terms", text)
                self.assertEqual(len(ranges), end-start)
                for lo, hi in ranges:
                    self.assertEqual(int(lo), cursor)
                    self.assertGreater(int(hi), cursor)
                    cursor = int(hi)
            self.assertEqual(cursor, b**e+1)

    def test_witness(self):
        self.assertEqual(witness(4, 17, set()), (1, 2))
        self.assertEqual(witness(4, 7, {7}), (0, 1))
        with self.assertRaises(ValueError):
            witness(4, 7, set())
        p, k = witness(5, 100, set())
        self.assertTrue(1 < p < 100-5**k and (100-5**k) % p == 0)
