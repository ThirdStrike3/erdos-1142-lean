"""Check tiny interval enumerations against a scalar proper-divisor search."""
from pathlib import Path
import os
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest

import plan


HERE = Path(__file__).resolve().parent
KNOWN_I = 558_847_850_738_933
KNOWN_N = 280_149_574_551_972_051_420_911_946_757_583_355
M = 501_298_473_603_407_557_935


def scalar(bit, first, stop, cap):
    # Check divisibility in n coordinates, without wheel or table phases.
    _, _, m = plan.interval(bit)
    powers = [2**e for e in range(1, bit + 1)]
    divisors = plan.primes(cap)
    survivors = []
    for i in range(first, stop):
        differences = [m * i - power for power in powers]
        if not any(difference > p and difference % p == 0
                   for p in divisors for difference in differences):
            survivors.append(i)
    return survivors


class SearchTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.temp = TemporaryDirectory()
        cls.addClassCleanup(cls.temp.cleanup)
        cls.primary, cls.checker = (Path(cls.temp.name) / f for f in ('search', 'check'))
        for binary in (cls.primary, cls.checker):
            subprocess.run([os.environ.get("CXX", "g++"), "-std=c++20", "-O2",
                            "-Wall", "-Wextra", "-Werror",
                            *(["-march=native"] if os.environ.get("BASE2_NATIVE") == "1"
                              and binary == cls.primary else []),
                            str(HERE / (binary.name + ".cpp")),
                            "-o", str(binary),
                            *(["-lgmpxx", "-lgmp"] if binary == cls.primary else [])], check=True)

    def compares(self, bit, skip, span, cap, expected=None, wheel=None):
        first, stop, _ = plan.interval(bit, skip, span)
        direct = scalar(bit, first, stop, cap)
        if expected is not None:
            self.assertEqual(direct, expected)
        wheel_size = str(wheel or (7 if bit >= 121 else 6))
        main = subprocess.run([self.primary, str(bit), wheel_size, "0", "0", "0", str(cap),
                               str(skip), str(span)], capture_output=True, text=True)
        layout = subprocess.check_output([sys.executable, str(HERE / "plan.py"), str(bit),
                                          "--skip", str(skip), "--span", str(span),
                                          "--cap", str(cap)], text=True)
        alt = subprocess.run([self.checker], input=layout, capture_output=True, text=True)
        for result in (main, alt):
            self.assertEqual(result.returncode, bool(direct), result.stderr)
            got = [int(line.split("i=")[1]) for line in result.stdout.splitlines()
                   if line.startswith("unresolved ")]
            self.assertEqual(sorted(got), direct)
            self.assertIn(f"first={first} stop={stop}", result.stdout)

    def test_control_survivor_and_divisor(self):
        first, _, _ = plan.interval(117)
        skip = KNOWN_I - first - 64
        self.compares(117, skip, 129, 467, [KNOWN_I])
        self.compares(117, skip, 129, 2000, [])
        self.assertEqual(KNOWN_I * M, KNOWN_N)
        self.assertEqual(KNOWN_N - 2**95, 487 * 575_255_718_558_297_318_868_055_749_457_101)

    def test_long_progressions_with_residual(self):
        first, _, _ = plan.interval(117)
        # A two-prime wheel leaves over 512 positions in each progression.
        # The known residual is inside a vector-sized batch when enabled.
        self.compares(117, KNOWN_I - first - 160_000, 300_013, 467,
                      [KNOWN_I], wheel=2)

    def test_131_threshold_in_gap(self):
        lower = 2**130
        threshold = lower + 131
        self.assertEqual(plan.forced(lower), M)
        self.assertEqual(plan.forced(threshold - 1), M)
        self.assertEqual(plan.forced(threshold), M * 131)
        self.assertGreater((lower // M + 1) * M, threshold)
        self.assertEqual(plan.interval(130)[2], M * 131)

    def test_edges(self):
        for bit, upper in [(116, False), (120, True), (127, True)]:
            first, stop, _ = plan.interval(bit)
            self.compares(bit, (stop - first - 65) if upper else 0, 65, 2000, [])
        for bit in range(128, 135):
            first, stop, _ = plan.interval(bit)
            self.compares(bit, 0, 65, 2000, [])
            self.compares(bit, stop - first - 65, 65, 2000, [])

    def test_full_endpoints_beyond_128_bits(self):
        for bit in range(127, 135):
            with self.subTest(bit=bit):
                output = subprocess.check_output(
                    [self.primary, str(bit), "7", "0", "0", "1", "2000"], text=True)
                header = dict(field.split("=", 1) for field in output.split())
                first, stop, m = plan.interval(bit)
                self.assertEqual(int(header["lower_exclusive"]), 2**bit)
                self.assertEqual(int(header["upper_inclusive"]), 2**(bit + 1))
                self.assertEqual(int(header["first"]), first)
                self.assertEqual(int(header["stop"]), stop)
                self.assertEqual(stop, 2**(bit + 1) // m + 1)

    def test_high_exponent_witnesses(self):
        controls = []
        for bit, p in ((128, 131), (134, 139)):
            first, _, m = plan.interval(bit)
            residue = pow(2, bit, p) * pow(m, -1, p) % p
            i = first + (residue - first) % p
            n = m * i
            self.assertGreater(n, 2**bit + p)
            self.assertEqual((n - 2**bit) % p, 0)
            self.assertEqual(plan.rows(bit - 1, first, m, p)[p][residue], 1)
            self.assertEqual(plan.rows(bit, first, m, p)[p][residue], 0)
            controls.append(f"    if (!has_witness({bit}, {p}, {residue})) return 2;")

        # Inspect the C++ row so another modulus cannot hide an omitted exponent.
        helper = Path(self.temp.name) / "witness"
        source = """
#define main search_cli_main
#include "search.cpp"
#undef main

bool has_witness(unsigned bit, unsigned p, unsigned residue) {
    Search s(bit, 200, 0, false);
    for (const auto& row : s.rows)
        if (row.p == p) return row.witness[residue] == bit;
    return false;
}

int main() {
    try {
        checked_multiplier(Big(1) << 64);
        return 3;
    } catch (const std::overflow_error&) {}
""" + "\n".join(controls) + """
}
"""
        subprocess.run([os.environ.get("CXX", "g++"), "-std=c++20", "-O2",
                        "-I", str(HERE), "-x", "c++", "-", "-o", str(helper),
                        "-lgmpxx", "-lgmp"], input=source, text=True, check=True)
        subprocess.run([helper], check=True)

    def test_independent_overflow_guard(self):
        headers = (f"1 2 {2**63} 7 10", f"1 {2**64 - 1} 17 7 10",
                   f"1 {2**64 - 2} 1 7 10")
        for header in headers:
            result = subprocess.run([self.checker], input=header + "\n", text=True,
                                    cwd=self.temp.name, capture_output=True)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("exceed safe multiplier range", result.stderr)

    def test_critical_product_and_rounding(self):
        critical = [3, 5, 11, 13, 19, 29, 37, 53, 59, 61, 67, 83, 101, 107]
        for q in critical:
            threshold = 2**(q - 1) + q
            self.assertNotEqual(plan.forced(threshold - 1) % q, 0)
            self.assertEqual(plan.forced(threshold) % q, 0)
        for bit in range(116, 135):
            first, stop, m = plan.interval(bit)
            self.assertEqual(m, M if bit < 130 else M * 131)
            self.assertLess(stop, 2**64)
            self.assertLessEqual(m * (first - 1), 2**bit)
            self.assertLess(2**bit, m * first)
            self.assertLessEqual(m * (stop - 1), 2**(bit + 1))
            self.assertLess(2**(bit + 1), m * stop)


if __name__ == "__main__":
    unittest.main()
