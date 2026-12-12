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
    powers = [2**e for e in range(1, bit + 1)]
    divisors = plan.primes(cap)
    survivors = []
    for i in range(first, stop):
        differences = [M * i - power for power in powers]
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
                            "-Wall", "-Wextra", "-Werror", str(HERE / (binary.name + ".cpp")),
                            "-o", str(binary)], check=True)

    def compares(self, bit, skip, span, cap, expected):
        first, stop, _ = plan.interval(bit, skip, span)
        self.assertEqual(scalar(bit, first, stop, cap), expected)
        wheel_size = "7" if bit >= 121 else "6"
        main = subprocess.run([self.primary, str(bit), wheel_size, "0", "0", "0", str(cap),
                               str(skip), str(span)], capture_output=True, text=True)
        layout = subprocess.check_output([sys.executable, str(HERE / "plan.py"), str(bit),
                                          "--skip", str(skip), "--span", str(span),
                                          "--cap", str(cap)], text=True)
        alt = subprocess.run([self.checker], input=layout, capture_output=True, text=True)
        for result in (main, alt):
            self.assertEqual(result.returncode, bool(expected), result.stderr)
            got = [int(line.split("i=")[1]) for line in result.stdout.splitlines()
                   if line.startswith("unresolved ")]
            self.assertEqual(sorted(got), expected)
            self.assertIn(f"first={first} stop={stop}", result.stdout)

    def test_control_survivor_and_divisor(self):
        first, _, _ = plan.interval(117)
        skip = KNOWN_I - first - 64
        self.compares(117, skip, 129, 467, [KNOWN_I])
        self.compares(117, skip, 129, 2000, [])
        self.assertEqual(KNOWN_I * M, KNOWN_N)
        self.assertEqual(KNOWN_N - 2**95, 487 * 575_255_718_558_297_318_868_055_749_457_101)

    def test_edges(self):
        for bit, upper in [(116, False), (120, True), (127, True)]:
            first, stop, _ = plan.interval(bit)
            self.compares(bit, (stop - first - 65) if upper else 0, 65, 2000, [])

    def test_full_128_bit_endpoint(self):
        output = subprocess.check_output([self.primary, "127", "7", "0", "0", "1", "2000"],
                                         text=True)
        header = dict(field.split("=", 1) for field in output.split())
        first, stop, m = plan.interval(127)
        self.assertEqual(int(header["lower_exclusive"]), 2**127)
        self.assertEqual(int(header["upper_inclusive"]), 2**128)
        self.assertEqual(int(header["first"]), first)
        self.assertEqual(int(header["stop"]), stop)
        self.assertEqual((2**128 - 1) // m, 2**128 // m)
        self.assertEqual(stop, 2**128 // m + 1)

    def test_critical_product_and_rounding(self):
        critical = [3, 5, 11, 13, 19, 29, 37, 53, 59, 61, 67, 83, 101, 107]
        for q in critical:
            threshold = 2**(q - 1) + q
            self.assertNotEqual(plan.forced(threshold - 1) % q, 0)
            self.assertEqual(plan.forced(threshold) % q, 0)
        for bit in range(116, 128):
            first, stop, m = plan.interval(bit)
            self.assertEqual(m, M)
            self.assertLessEqual(m * (first - 1), 2**bit)
            self.assertLess(2**bit, m * first)
            self.assertLessEqual(m * (stop - 1), 2**(bit + 1))
            self.assertLess(2**(bit + 1), m * stop)


if __name__ == "__main__":
    unittest.main()
