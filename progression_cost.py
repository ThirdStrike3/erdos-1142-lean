"""Estimate progression costs and emit a bounded kernel benchmark, never a coverage theorem."""
import argparse
from math import prod
from random import Random

from generate_progression import BASE, CRITICAL, MODULI, band_data, lean_row


def parameters(bit):
    lower, upper, m = 2**bit, 2**(bit+1), BASE
    for q in CRITICAL:
        if bit == q-2:
            upper += q
        if bit >= q-1:
            m *= q
        if bit == q-1:
            lower += q
    first, stop = lower//m+1, upper//m+1
    k = bit if 2**bit+max(MODULI) < m*first else bit-1
    return m, first, stop, k


def benchmark(bit, samples, max_tile_bits, short):
    m, first, stop, k = parameters(bit)
    rows, splits, stride = band_data(m, k, stop-first, max_tile_bits)
    width = (stop-first+stride-1)//stride
    print("import ProgressionFast" if short else "import Progression")
    print("open Sieve\nset_option maxRecDepth 8192\nset_option Elab.async false")
    print("set_option maxHeartbeats 0\nprivate def sampleTiles : List StridedRow := [")
    terms = []
    for entry in rows[len(splits):]:
        p, residues, _ = entry
        kept = set(residues)
        mask = sum(1 << j for j in range(p) if stride*j % p in kept)
        depth = ((width+p-1)//p).bit_length()
        terms.append(f"  ⟨{lean_row(entry)}, {pow(stride, -1, p)}, {mask}, {depth}⟩")
    print(",\n".join(terms) + "]")
    rng = Random(1142)
    starts = set()
    target = min(samples, prod(len(residues) for _, residues, _ in splits))
    while len(starts) < target:
        # Reconstruct the CRT representative using the full product.
        r = sum(rng.choice(rs) * (stride//p) * pow(stride//p, -1, p)
                for p, rs, _ in splits) % stride
        starts.add(first + (r-first) % stride)
    evaluator = "shortBlock" if short else "stridedBlock"
    for start in sorted(starts):
        print(f"example : {evaluator} {start} {stride} {stop} sampleTiles = 0 := by decide +kernel")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bit", type=int, choices=range(77, 128))
    parser.add_argument("--sample", type=int, choices=range(1, 1025), metavar="1..1024")
    parser.add_argument("--tile-log2", type=int, choices=range(16, 27), default=19)
    parser.add_argument("--short", action="store_true", help="benchmark the short-circuit evaluator")
    args = parser.parse_args()
    max_tile_bits = 1 << args.tile_log2
    m, first, stop, k = parameters(args.bit)
    rows, splits, stride = band_data(m, k, stop-first, max_tile_bits)
    if args.sample:
        benchmark(args.bit, args.sample, max_tile_bits, args.short)
        return
    count = prod(len(residues) for _, residues, _ in splits)
    width = (stop-first+stride-1)//stride
    print(f"multipliers={stop-first:,} exponent={k} stride={stride:,}")
    print(f"leaves={count:,} bits/leaf<={width:,} total_mask_bits<={count*width:,}")
    print(f"terminal_filters={len(rows)-len(splits)} split_moduli={[p for p, _, _ in splits]}")


if __name__ == "__main__":
    main()
