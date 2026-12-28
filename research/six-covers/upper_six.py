"""Pigeonhole certificate for all covers of size at most six."""
from itertools import combinations, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "four-covers"))
from verify import polynomial, prime_divisors, resultant

TARGET = {3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 47, 53, 59, 61,
          67, 71, 73, 79, 103, 167, 197}


def main():
    shared = set()
    for j, h in combinations((2, 3, 4, 5, 6, 7, 9), 2):
        for k, t in product(range(1, j), range(1, h)):
            f, g = polynomial(j, k), polynomial(h, t)
            r = resultant(f, g)
            assert r
            for p in prime_divisors(r):
                if p in shared:
                    continue
                for x in range(p):
                    if ((x**j + 1 - x**k) % p == 0 and
                            (x**h + 1 - x**t) % p == 0):
                        shared.add(p)
                        break
    assert shared == TARGET and len(shared) == 23
    print("Upper bound", len(shared), sorted(shared))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main()
