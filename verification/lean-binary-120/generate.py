"""Emit a bounded Lean coverage pilot or sampled CRT leaf checks."""
import argparse
from math import gcd, isqrt, prod
from pathlib import Path
from random import Random
from unittest.mock import patch
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
import generate_progression as progression
from generate_progression import band_parameters, lean_list, lean_row, ranked_rows, row, table_check


WHEELS = {
    "wide": (2, 131, 139, 149, 7),
    "medium": (2, 131, 139, 149, 163),
    "narrow": (2, 131, 139, 149, 163, 173),
}
PILOT_WHEEL = (2, 131, 139)
PILOT_LENGTH = 2**30


def terminal_rows(m, k, wheel):
    ranked = ranked_rows(m, k)
    ranked.extend(row(m, k, p) for p in range(470, 998)
                  if gcd(m, p) == 1 and all(p % d for d in range(2, isqrt(p) + 1)))
    return [entry for entry in ranked if entry[0] not in wheel]


def tile_terms(rows, stride, width):
    result = []
    for entry in rows:
        p, rests, _ = entry
        allowed = set(rests)
        mask = sum(1 << j for j in range(p) if stride*j % p in allowed)
        depth = ((width + p - 1)//p).bit_length()
        result.append(f"  ⟨{lean_row(entry)}, {pow(stride, -1, p)}, {mask}, {depth}⟩")
    return ",\n".join(result)


def setup(imports):
    return [*imports, "", "open Sieve", "set_option maxRecDepth 8192",
            "set_option maxHeartbeats 0", "set_option Elab.async false", ""]


def pilot():
    lower, _, m, k, first, _ = band_parameters(118)
    stop = first + PILOT_LENGTH
    upper = m * (stop - 1)
    stride = prod(PILOT_WHEEL)
    width = (PILOT_LENGTH + stride - 1)//stride
    splits = [row(m, k, p) for p in PILOT_WHEEL]
    terminal = terminal_rows(m, k, PILOT_WHEEL)[:55]
    rows = splits + terminal
    terms = []
    cur = 1
    for p, residues, _ in splits:
        terms.append(f"⟨{p}, {lean_list(residues)}, {pow(cur, -1, p)}⟩")
        cur *= p
    yield from setup(["import CriticalPrimes", "import ProgressionFast"])
    yield "namespace Sieve.Band118Pilot"
    yield "private def rows : List ProgressionRow := [\n  " + ",\n  ".join(map(lean_row, rows)) + "]"
    yield "private def splits : List Split := [" + ",\n  ".join(terms) + "]"
    yield "private def tiles : List StridedRow := [\n" + tile_terms(terminal, stride, width) + "]"
    yield from table_check("filtersOK", "rows", f"(validProgression {m} {k} {first})",
                           len(rows), "ProgressionRow", True)
    yield "private theorem splitsOK : splitChecks rows 1 splits := by decide +kernel"
    yield from table_check("tilesOK", "tiles", f"(stridedOK (finalStride 1 splits) {width} rows)",
                           len(terminal), "StridedRow", True)
    yield f"""
theorem covered : Covered {m} {first} {stop} := by
  refine progressionShort filtersOK splitsOK tilesOK (by decide) (by decide +kernel)
    (by decide +kernel) ?_
  decide +kernel

theorem exclusion {{n : Nat}} (h : Clear n) (lo : {lower} < n)
    (hi : n ≤ {upper}) : False := by
  obtain ⟨i, rfl⟩ := dvd{m} h (by omega)
  exact covered i (by omega) (by omega) h

#print axioms covered
#print axioms exclusion
end Sieve.Band118Pilot"""


def benchmark(bit, wheel, sample_count):
    _, _, m, k, first, stop = band_parameters(bit)
    stride = prod(wheel)
    width = (stop - first + stride - 1)//stride
    leaves = [row(m, k, p)[1] for p in wheel]
    terminal = terminal_rows(m, k, wheel)
    yield from setup(["import ProgressionFast"])
    yield f"-- Band {bit}, stride {stride}, {prod(map(len, leaves))} leaves, at most {width} bits per leaf."
    yield "private def tiles : List StridedRow := [\n" + tile_terms(terminal, stride, width) + "]"
    rng = Random(1142)
    starts = set()
    while len(starts) < sample_count:
        residue = sum(rng.choice(rs)*(stride//p)*pow(stride//p, -1, p)
                      for p, rs in zip(wheel, leaves)) % stride
        starts.add(first + (residue - first) % stride)
    for j, start in enumerate(sorted(starts)):
        yield f"theorem sample{j} : shortBlock {start} {stride} {stop} tiles = 0 := by decide +kernel"


def estimate_source(bit, wheel):
    # Reuse the existing sharded source layout and count it in memory.
    def full_plan(_bit, m, k, _width):
        chosen = [row(m, k, p) for p in wheel]
        splits = []
        stride = 1
        for p, residues, _ in chosen:
            splits.append((p, residues, pow(stride, -1, p)))
            stride *= p
        return chosen + terminal_rows(m, k, wheel), splits, stride

    with patch.object(progression, "band_plan", full_plan), patch.dict(
            progression.PREFIX_MODULE_DEPTHS, {bit: 2}):
        sizes = [len(source.encode()) for _, source in progression.certificate_sources(bit)]
    return f"modules={len(sizes)} source_bytes={sum(sizes)} largest_source_bytes={max(sizes)}"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    operation = parser.add_mutually_exclusive_group()
    operation.add_argument("--benchmark", type=int, choices=(118, 119))
    operation.add_argument("--estimate-source", type=int, choices=(118, 119))
    parser.add_argument("--wheel", choices=WHEELS, default="wide")
    parser.add_argument("--samples", type=int, choices=range(1, 513), default=64, metavar="1..512")
    args = parser.parse_args()
    if args.estimate_source is not None:
        print(estimate_source(args.estimate_source, WHEELS[args.wheel]))
        return
    lines = pilot() if args.benchmark is None else benchmark(
        args.benchmark, WHEELS[args.wheel], args.samples)
    print("\n".join(lines))


if __name__ == "__main__":
    main()
