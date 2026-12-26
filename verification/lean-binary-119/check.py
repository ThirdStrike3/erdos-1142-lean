"""Independently strike every selected CRT lane with periodic prime filters."""
from itertools import product
from math import prod
from pathlib import Path
import re

from generate_extension import BLOCK_LOG, BLOCKS, FILTERS, PILOT_WHEEL, band_parameters, source, terminal_rows


def main():
    block_size = 1 << BLOCK_LOG
    path = Path(__file__).with_name("Band118Extension.lean")
    text = path.read_text()
    assert "\n".join(source(BLOCKS)) + "\n" == text

    lower, upper, m, k, first, full_stop = band_parameters(118)
    assert lower == 2**118 and upper == 2**119
    assert m * (first - 1) <= lower < m * first
    stop = first + BLOCKS * block_size
    assert stop <= full_stop
    endpoint = m * (stop - 1)
    assert f"n ≤ {endpoint}" in text

    # Direct CRT sum, independent of the generator's successive lifting.
    stride = prod(PILOT_WHEEL)
    wheel = []
    for p in PILOT_WHEEL:
        assert 2**k + p < m * first
        banned = {pow(2, e, p) for e in range(1, k + 1)}
        coeff = stride // p * pow(stride // p, -1, p)
        wheel.append([coeff * r for r in range(p) if m * r % p not in banned])
    residues = sorted({sum(digits) % stride for digits in product(*wheel)})
    assert len(residues) == prod(map(len, wheel))

    # Build masks by solving m*(a+stride*j) ≡ 2^e mod p for j,
    # using a geometric series rather than repeated self-shifts.
    width = (block_size + stride - 1) // stride
    filters = []
    for p, _, _ in terminal_rows(m, k, PILOT_WHEEL)[:FILTERS]:
        assert 2**k + p < m * first
        inv = pow(m * stride, -1, p)
        bad = {pow(2, e, p) * inv % p for e in range(1, k + 1)}
        cycle = (1 << p) - 1 - sum(1 << j for j in bad)
        repetitions = (width + 2*p - 1) // p
        periodic = cycle * ((1 << (p * repetitions)) - 1) // ((1 << p) - 1)
        filters.append((p, pow(stride, -1, p), periodic))

    intervals = [tuple(map(int, match)) for match in re.findall(
        rf"private theorem part\d+ : Covered {m} (\d+) (\d+) :=", text)]
    assert intervals == [(a, a + block_size) for a in range(first, stop, block_size)]
    for lo, hi in intervals:
        for r in residues:
            a = lo + (r - lo) % stride
            if a >= hi:
                continue
            live = (1 << ((hi - 1 - a) // stride + 1)) - 1
            for p, inv, mask in filters:
                live &= mask >> (a * inv % p)
                if not live:
                    break
            assert not live, (lo, a)
    print(f"{len(intervals)} contiguous blocks, {len(residues)} CRT lanes per block")
    print(f"Excluded interval [{lower + 1}, {endpoint}] inclusive")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run the check with Python assertions enabled")
    main()
