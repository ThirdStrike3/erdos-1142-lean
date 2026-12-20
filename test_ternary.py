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

    def check_hits(self, text, namespace, lo, stop):
        section = text.split(f"namespace {namespace}\n")[1].split(f"end {namespace}\n")[0]
        hits = section.split("private def ws : List Hit := [")[1].split("]")[0]
        splits = section.split("private def ss", 1)[1].split("private def check")[0]
        d = 1
        for p in re.findall(r"⟨(\d+), \[", splits):
            d *= int(p)
        for a, j, p, i in re.findall(r"⟨(\d+), (\d+), (\d+), (\d+)⟩", hits):
            n = int(a) + d*int(j)
            self.assertTrue(lo <= n < stop)
            self.assertGreater(int(i), 0)
            diff = n-3**int(i)
            self.assertTrue(1 < int(p) < diff and diff % int(p) == 0)

    def test_hits(self):
        for start, end in GROUPS:
            text = (ROOT / f"TernaryTo{end}.lean").read_text(encoding="utf8")
            for k in range(start, end):
                self.check_hits(text, f"Band{k}", *interval(k))

    def test_extension_boundaries_and_hits(self):
        cases = (
            (44, "Gap43", 3**43+1, 3**43+468),
            (44, "Band43", 3**43+468, 3**44+468),
            (45, "Band44", 3**44+468, 3**45+1),
        )
        cursor = 3**43+1
        for module, namespace, lo, stop in cases:
            with self.subTest(namespace=namespace):
                self.assertEqual(lo, cursor)
                cursor = stop
                text = (ROOT / f"TernaryTo{module}.lean").read_text(encoding="utf8")
                section = text.split(f"namespace {namespace}\n")[1].split(f"end {namespace}\n")[0]
                self.assertIn(f"theorem empty : EmptyBand 3 {lo} {stop} :=", section)
                self.check_hits(text, namespace, lo, stop)
        self.assertEqual(cursor, 3**45+1)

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
