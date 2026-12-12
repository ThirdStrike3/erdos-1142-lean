"""Propose terminal filter prefixes by the independent bounded modular sieve."""
import json
from math import prod
from time import process_time
from generate_progression import BANDS, band_parameters, full_band_plan
from test_progression import BLOCK, powers_by_doubling, wheel_residues


def longest_prefix(low, stop, m, exponent, split_moduli, terminal_moduli):
    stride = prod(split_moduli)
    forbidden = {p: powers_by_doubling(p, exponent)
                 for p in (*split_moduli, *terminal_moduli)}
    patterns = []
    for p in terminal_moduli:
        mask = sum(1 << j for j in range(p) if m*stride*j % p not in forbidden[p])
        repetitions = (BLOCK+p-1)//p+1
        period = ((1 << (p*repetitions))-1)//((1 << p)-1)
        patterns.append((p, mask*period, pow(stride, -1, p)))
    longest = 0
    for residue in wheel_residues(m, split_moduli, forbidden):
        first = low + (residue-low) % stride
        count = max(0, (stop-1-first)//stride+1)
        for offset in range(0, count, BLOCK):
            start = first + offset*stride
            live = (1 << min(BLOCK, count-offset))-1
            for number, (p, mask, inverse) in enumerate(patterns, 1):
                live &= mask >> (start*inverse % p)
                if not live:
                    longest = max(longest, number)
                    break
            else:
                raise ValueError(f"survivor at multiplier {start+stride*(live.bit_length()-1)}")
    return longest


if __name__ == "__main__":
    for bit in BANDS:
        cpu = process_time()
        _, _, m, k, first, stop = band_parameters(bit)
        rows, splits, _ = full_band_plan(bit, m, k, stop-first)
        split_moduli = tuple(p for p, _, _ in splits)
        terminal_moduli = tuple(p for p, _, _ in rows[len(splits):])
        count = longest_prefix(first, stop, m, k, split_moduli, terminal_moduli)
        print(json.dumps(dict(bit=bit, previous=len(terminal_moduli), needed=count,
                              cpu=round(process_time()-cpu, 3))), flush=True)
