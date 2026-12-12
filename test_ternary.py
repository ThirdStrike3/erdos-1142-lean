"""Independent checks for the layout and sparse witnesses of the Lean sieve."""
import re
import unittest

from generate_ternary import BASE, END, GROUPS, ROOT, data, interval, source


class Ternary(unittest.TestCase):
    def test_contiguous(self):
        next_k, cursor = 6, 1331
        for start, end in GROUPS:
            self.assertEqual(next_k, start)
            text = (ROOT / f"TernaryTo{end}.lean").read_text(encoding="utf8")
            verified = re.findall(r"theorem empty : EmptyBand 3 (\d+) (\d+) :=", text)
            self.assertEqual(len(verified), end-start)
            for k, (lo, stop) in enumerate(verified, start):
                self.assertEqual(int(lo), cursor)
                self.assertEqual((int(lo), int(stop)), interval(k))
                self.assertGreater(cursor, BASE**k+467)
                cursor = int(stop)
            next_k = end
        self.assertEqual((next_k, cursor), (END, 3**43+1))

    def test_hits(self):
        for start, end in GROUPS:
            text = (ROOT / f"TernaryTo{end}.lean").read_text(encoding="utf8")
            for k in range(start, end):
                section = text.split(f"namespace Band{k}\n")[1].split(f"end Band{k}\n")[0]
                hits = section.split("private def ws : List Hit := [")[1].split("]")[0]
                splits = section.split("private def ss", 1)[1].split("private def check")[0]
                d = 1
                for p in re.findall(r"⟨(\d+), \[", splits):
                    d *= int(p)
                lo, stop = interval(k)
                for a, j, p, i in re.findall(r"⟨(\d+), (\d+), (\d+), (\d+)⟩", hits):
                    n = int(a) + d*int(j)
                    self.assertTrue(lo <= n < stop)
                    self.assertGreater(int(i), 0)
                    diff = n-3**int(i)
                    self.assertTrue(1 < int(p) < diff and diff % int(p) == 0)

    def test_first_band(self):
        # Independent scalar scan of every position passing the selected rows.
        wheel, tiles, hits, width = data(6)
        lo, stop = interval(6)
        d = 1
        for p, _ in wheel:
            d *= p
        survivors = set()
        for n in range(lo, stop):
            if all(n % p in allowed for p, allowed in wheel) and all(
                    (mask >> (n*inv % p)) & 1 for p, mask, inv, _ in tiles):
                survivors.add(n)
        self.assertEqual(survivors, {a+d*j for a,j,_,_ in hits})
        self.assertEqual(width, (stop-lo+d-1)//d)

    def test_early_regeneration(self):
        self.assertEqual(source(6,31).encode(), (ROOT / "TernaryTo31.lean").read_bytes())
