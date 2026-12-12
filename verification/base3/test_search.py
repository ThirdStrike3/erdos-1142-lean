"""Tests against trial division and an independent arbitrary-integer sieve."""
import argparse
from math import isqrt
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / "verification"))
from check_powers import independent
from power_search import search_band


def prime(x):
    return x > 1 and all(x % d for d in range(2, isqrt(x) + 1))


def trial(lo, hi):
    live = []
    for n in range(lo, hi + 1):
        x = 3
        while x < n and (n - x == 1 or prime(n - x)):
            x *= 3
        if x >= n:
            live.append(n)
    return live


def run(executable, lo, hi, mode):
    cmd = [executable, str(lo), str(hi), "2", *mode]
    r = subprocess.run(cmd, text=True, capture_output=True)
    if r.returncode not in (0, 2):
        raise RuntimeError(f"{cmd}: {r.stderr}")
    live = [int(line.split()[1]) for line in r.stdout.splitlines()
            if line.startswith("unresolved ")]
    assert r.returncode == (2 if live else 0), r.stdout
    return live


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("executable")
    args = parser.parse_args()
    for lo, hi in [(4, 100000), (3**8-1000, 3**8+2000), (3**10-1000, 3**10+2000)]:
        expected = trial(lo, hi)
        for mode in ([], ["check"]):
            assert run(args.executable, lo, hi, mode) == expected, (lo, hi, mode)
        print(f"Trial division agrees on [{lo}, {hi}], including {len(expected)} survivors.")
    # Use the pinned revision's separately implemented Python verifier with a
    # small exact endpoint. Its reference interval ends at the nominated power.
    for k in range(45, 51):
        lo, hi = 3**k - 65536, 3**k
        expected = sorted(n for n, _ in independent(3, k, lower=lo))
        for mode in ([], ["check"]):
            assert run(args.executable, lo, hi, mode) == expected, (k, mode)
        print(f"Independent Python verifier agrees on [{lo}, {hi}].")
        if k < 50:
            lo, hi = 3**k + 1, 3**k + 65536
            expected = sorted(n for n, _ in search_band(3, k-1, lo, hi)["hits"])
            for mode in ([], ["check"]):
                assert run(args.executable, lo, hi, mode) == expected, (k, mode)
            print(f"Python search agrees on [{lo}, {hi}] after the join.")
