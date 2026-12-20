"""Independent progression tests. Only the selected moduli come from the planner."""
import unittest
from math import gcd, prod
from pathlib import Path

from generate_progression import (BASE, BANDS, CRITICAL, band_plan, band_parameters,
                                  certificate_sources, critical_source)


ROOT = Path(__file__).resolve().parent
BLOCK = 1 << 16


def powers_by_doubling(p, exponent):
    value = 1
    residues = set()
    for _ in range(exponent):
        value = 2 * value % p
        residues.add(value)
    return residues


def survivors(low, stop, m, exponent, split_moduli, terminal_moduli):
    """Strike the wheel directly, then strike small slices of its progressions."""
    stride = prod(split_moduli)
    forbidden = {p: powers_by_doubling(p, exponent)
                 for p in (*split_moduli, *terminal_moduli)}
    inverse = {p: pow(m * stride, -1, p) for p in terminal_moduli}
    for r in range(stride):
        if any(m*r % p in forbidden[p] for p in split_moduli):
            continue
        first = low + (r-low) % stride
        count = max(0, (stop - 1 - first)//stride + 1)
        for offset in range(0, count, BLOCK):
            start = first + offset * stride
            size = min(BLOCK, count-offset)
            live = bytearray(b'\1') * size
            for p in terminal_moduli:
                for residue in forbidden[p]:
                    digit = (residue - m * start) * inverse[p] % p
                    if digit < size:
                        live[digit::p] = bytes((size - 1 - digit)//p + 1)
                if 1 not in live:
                    break
            yield from (start+stride*j for j in range(size) if live[j])


class ProgressionTests(unittest.TestCase):
    def test_boundaries_and_regeneration(self):
        self.assertEqual(critical_source(), (ROOT / "CriticalPrimes.lean").read_text(encoding="utf-8"))
        endpoint = 2**77
        for bit in BANDS:
            lower, upper, m, exponent, first, stop = band_parameters(bit)
            self.assertEqual(lower, endpoint)
            self.assertLessEqual(m*(first-1), lower)
            self.assertLess(lower, m*first)
            self.assertLessEqual(m*(stop-1), upper)
            self.assertLess(upper, m*stop)
            rows, _, _ = band_plan(bit, m, exponent, stop-first)
            self.assertLess(2**exponent + max(p for p, _, _ in rows), m*first)
            for module, source in certificate_sources(bit):
                self.assertEqual(source, (ROOT / f"{module}.lean").read_text(encoding="utf-8"))
            endpoint = upper

    def test_critical_tables_and_negative_controls(self):
        m = BASE
        for q in CRITICAL:
            self.assertEqual(gcd(m, q), 1)
            self.assertEqual(powers_by_doubling(q, q-1), set(range(1, q)))
            self.assertNotIn(1, powers_by_doubling(q, q-2))
            self.assertGreater(q-1, 63)
            self.assertLess(q-1, 128)
            threshold = 2**(q-1) + q
            self.assertEqual(threshold % q, 2**(q-1) % q)
            self.assertEqual(threshold - 2**(q-1), q)
            m *= q
        self.assertEqual(2**128 // m, 678801921088924310)

    def test_independent_progressions(self):
        for bit in BANDS:
            with self.subTest(bit=bit):
                _, _, m, exponent, first, stop = band_parameters(bit)
                rows, splits, _ = band_plan(bit, m, exponent, stop-first)
                for p, kept, inverse in rows:
                    self.assertEqual(m * inverse % p, 1)
                    excluded = powers_by_doubling(p, exponent)
                    self.assertEqual(kept, tuple(r for r in range(p) if m*r % p not in excluded))
                split_moduli = tuple(p for p, _, _ in splits)
                terminal_moduli = tuple(p for p, _, _ in rows[len(splits):])
                check = survivors_bits if bit >= 89 else survivors
                self.assertIsNone(next(check(first, stop, m, exponent, split_moduli,
                                             terminal_moduli), None))

    def test_band112_removed_filter(self):
        _, _, m, exponent, first, stop = band_parameters(112)
        rows, splits, _ = band_plan(112, m, exponent, stop-first)
        wheel = tuple(p for p, _, _ in splits)
        tiles = tuple(p for p, _, _ in rows[len(splits):])
        i = 16633641034281
        self.assertTrue(first <= i < stop)
        self.assertIn(409, tiles)
        self.assertEqual((m*i - 2**97) % 409, 0)
        without = tuple(p for p in tiles if p != 409)
        self.assertEqual(list(survivors_bits(i, i+1, m, exponent, wheel, without)), [i])
        self.assertEqual(list(survivors_bits(i, i+1, m, exponent, wheel, tiles)), [])

    def test_expanded_filters_reject_known_residual(self):
        bit = 117
        _, _, m, exponent, first, stop = band_parameters(bit)
        rows, _, _ = band_plan(bit, m, exponent, stop-first)
        i = 558847850738933
        self.assertTrue(first <= i < stop)
        for p, _, _ in rows:
            if p <= 467:
                self.assertNotIn(m*i % p, powers_by_doubling(p, exponent))
        self.assertIn(487, [p for p, _, _ in rows])
        delta = m*i - 2**95
        self.assertGreater(delta, 487)
        self.assertEqual(delta % 487, 0)

    def test_toy_example_and_removed_filter(self):
        # 7 has an odd multiplier but 7 ≡ 2 mod 5 for exponent 1.
        self.assertEqual(list(survivors(7, 8, 1, 1, (2,), (5,))), [])
        self.assertEqual(list(survivors(7, 8, 1, 1, (2,), ())), [7])
        self.assertEqual(list(survivors_bits(7, 8, 1, 1, (2,), (5,))), [])
        self.assertEqual(list(survivors_bits(7, 8, 1, 1, (2,), ())), [7])

    def test_independent_methods_agree_with_scalar_search(self):
        m, k = 15, 6
        splits, tiles = (2, 7), (11, 13, 17)
        for low, stop in [(0, 155), (900, 1120), (2000, 2199)]:
            scalar = [i for i in range(low, stop)
                      if all(m*i % p != pow(2, e, p)
                             for p in (*splits, *tiles) for e in range(1, k+1))]
            self.assertEqual(sorted(survivors(low, stop, m, k, splits, tiles)), scalar)
            self.assertEqual(sorted(survivors_bits(low, stop, m, k, splits, tiles)), scalar)


def wheel_residues(m, moduli, forbidden, start=0, stride=1):
    if not moduli:
        yield start
        return
    p, *rest = moduli
    # Walk a modular orbit, independently of the planner's inverse-based digit.
    for digit in range(p):
        candidate = start + stride*digit
        if m*candidate % p not in forbidden[p]:
            yield from wheel_residues(m, rest, forbidden, candidate, stride*p)


def survivors_bits(low, stop, m, exponent, split_moduli, terminal_moduli):
    """Independent test using geometric-series repetition in bounded blocks."""
    stride = prod(split_moduli)
    forbidden = {p: powers_by_doubling(p, exponent)
                 for p in (*split_moduli, *terminal_moduli)}
    patterns = {}
    for p in terminal_moduli:
        mask = sum(1 << j for j in range(p) if m*stride*j % p not in forbidden[p])
        repetitions = (BLOCK + p - 1)//p + 1
        period = ((1 << (p*repetitions)) - 1)//((1 << p) - 1)
        patterns[p] = mask*period, pow(stride, -1, p)
    for r in wheel_residues(m, split_moduli, forbidden):
        first = low + (r-low) % stride
        count = max(0, (stop - 1 - first)//stride + 1)
        for offset in range(0, count, BLOCK):
            start = first + offset*stride
            size = min(BLOCK, count-offset)
            live = (1 << size)-1
            for p, (mask, inverse) in patterns.items():
                live &= mask >> (start*inverse % p)
                if not live:
                    break
            while live:
                index = live.bit_length()-1
                yield start+index*stride
                live ^= 1 << index
