"""Independent trial division, scalar sieve comparison, and regeneration tests."""
import unittest
from pathlib import Path
from generate import generate, code
from search import prime, masks, bands

def direct(n, allow_one=True):
    return n > 2 and all((allow_one and n - (1 << k) == 1) or prime(n - (1 << k))
                         for k in range(1, n.bit_length()) if 1 << k < n)

class Tests(unittest.TestCase):
    def test_direct(self):
        for allow, expected in [(True, [3,4,5,7,9,15,21,45,75,105]),
                                (False, [4,7,15,21,45,75,105])]:
            self.assertEqual([n for n in range(100001) if direct(n, allow)], expected)

    def test_boundaries_and_masks(self):
        end = 105
        for lo, hi, m, K in bands:
            self.assertEqual(lo, end)
            end = hi
            candidates = range(lo//m+1, hi//m+1)
            for p, z, s in masks(lo,hi,m,K):
                self.assertLessEqual((1<<K)+p,lo)
                inv = pow(m, -1, p)
                self.assertEqual(m * inv % p, 1)
                self.assertNotEqual(m * (inv + 1) % p, 1)
                self.assertEqual({r for r in range(p) if not z >> r & 1},
                                 {inv * (1 << k) % p for k in range(1, K+1)})
                c = code(m,p,K)
                for r in range(p):
                    if not (z >> r) & 1:
                        k = (c >> (6*r)) & 63
                        self.assertTrue(1 <= k <= K and (m*r-2**k)%p == 0)
                forbidden = {2**k % p for k in range(1,K+1)}
                candidates = [i for i in candidates if m*i % p not in forbidden]
                self.assertEqual(len(candidates),s.bit_count())
                raw = s.to_bytes(hi//m//8+1,'little')
                self.assertTrue(all(raw[i//8] & (1<<(i%8)) for i in candidates))
            self.assertFalse(candidates)
        self.assertEqual(end, 2**44 - 1)

    def test_regeneration(self):
        self.assertEqual(Path("Certificate.lean").read_text(encoding="utf8"),
                         "\n".join(generate())+"\n")

if __name__ == '__main__':
    unittest.main()
