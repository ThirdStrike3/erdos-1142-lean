"""Independent residue checks for the second-largest exponent theorem."""
from itertools import product
from math import isqrt, lcm
from pathlib import Path
import re


def pattern(b, primes):
    slots = []
    for p in primes:
        assert 1 < p < b and all(p % d for d in range(2, isqrt(p)+1))
        order = next(k for k in range(1, p) if pow(b, k, p) == 1)
        slots.append((p, order))
    start = max(d for p, d in slots) + 1
    period = lcm(*(d for p, d in slots))
    seen = [set() for _ in slots]
    failed = set()
    for j in range(1, start+period):
        hit = False
        for i, (p, _) in enumerate(slots):
            x = pow(b, j, p)
            hit |= (x+1) % p in seen[i]
            seen[i].add(x)
        if j >= 2 and not hit:
            failed.add(j)
    return failed, start, period


def main():
    source = Path(__file__).with_name("uniform-tests.tex").read_text(encoding="utf8")
    proof = source.split(r"\label{th:second}")[1].split(r"\end{proof}")[0]
    rows = re.findall(r"^(\d+)&(\d+)&(\d+)&(\d+)&(\d+)", proof, re.M)
    tables = {}

    def detects(i, j):
        failed, start, period = tables[i]
        return (j if j < start else start + (j-start) % period) in failed

    for row in rows:
        i, b, p, q, f = map(int, row)
        assert i not in tables and len({7, p, q}) == 3
        tables[i] = pattern(b, [7, p, q])
        failed, start, period = tables[i]
        assert detects(i, f) and period % 6 == 0
        assert all(j % 6 == 3 for j in failed)
        assert not any(detects(i, j) for j in (3, 9, 15, 21, 33, 99))
        rules = {
            5: lambda j: j % 858 == 429,
            6: lambda j: j % 8250 == 4125,
            9: lambda j: j % 58 == 29,
            11: lambda j: j % 106 == 53 or j in (39, 63, 81) and j < start,
        }
        if i in rules:
            assert period % {5: 858, 6: 8250, 9: 58, 11: 106}[i] == 0
            assert all(rules[i](j) for j in failed)
    assert set(tables) == {0, 1, 4, 5, 6, 9, 11, 12, 14}

    assert not any(detects(i, 1876875) for i in (4, 9, 11))
    assert not any(detects(4, j) for j in range(1537, 13833, 3074))
    assert not any(detects(i, 27405) for i in (5, 6, 11))
    assert not any(detects(i, j) for i in (5, 11) for j in range(4125, 27405, 8250))
    assert [j for j in range(429, 27405, 858) if detects(11, j)] == [22737]
    assert not any(detects(i, 4125) for i in (5, 9, 11, 0, 1, 12, 14))
    vals = [[j for j in range(2, 1828) if detects(i, j)] for i in (5, 9, 11)]
    assert vals == [[429, 1287], [87, 609, 1305, 1479, 1653, 1827],
                    [39, 63, 81, 477, 795, 1431]]
    winners = [a for a in product(*vals) if all(any(detects(i, j) for j in a)
                                                for i in (0, 1, 12, 14))]
    assert winners == [(1287, 1827, 39)]
    print("Verified nine manuscript rows. Unique choice among 72:", winners[0])


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main()
