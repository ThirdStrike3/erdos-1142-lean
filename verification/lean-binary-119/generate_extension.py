"""Generate a contiguous kernel-checked extension of the base-2 pilot."""
import argparse
from math import prod
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "lean-binary-120"))
from generate import PILOT_WHEEL, setup, terminal_rows, tile_terms
from generate_progression import band_parameters, lean_list, lean_row, row, table_check

BLOCKS = 16
BLOCK_LOG = 30
FILTERS = 96


def source(blocks, block_size=1 << BLOCK_LOG):
    lower, _, m, k, first, full_stop = band_parameters(118)
    stop = first + blocks * block_size
    if not first < stop <= full_stop:
        raise ValueError("the requested blocks must lie within band 118")
    endpoint = m * (stop - 1)
    stride = prod(PILOT_WHEEL)
    width = (block_size + stride - 1) // stride
    splits = [row(m, k, p) for p in PILOT_WHEEL]
    terminal = terminal_rows(m, k, PILOT_WHEEL)[:FILTERS]
    rows = splits + terminal

    yield from setup(["import CriticalPrimes", "import ProgressionFast"])
    yield "namespace Sieve.Band118Extension"
    yield "private def rows : List ProgressionRow := [\n  " + ",\n  ".join(map(lean_row, rows)) + "]"
    terms = []
    prefix = 1
    for p, residues, _ in splits:
        terms.append(f"⟨{p}, {lean_list(residues)}, {pow(prefix, -1, p)}⟩")
        prefix *= p
    yield "private def splits : List Split := [" + ",\n  ".join(terms) + "]"
    yield "private def tiles : List StridedRow := [\n" + tile_terms(terminal, stride, width) + "]"
    yield from table_check("filtersOK", "rows", f"(validProgression {m} {k} {first})",
                           len(rows), "ProgressionRow", True)
    yield "private theorem splitsOK : splitChecks rows 1 splits := by decide +kernel"
    yield from table_check("tilesOK", "tiles", f"(stridedOK (finalStride 1 splits) {width} rows)",
                           len(terminal), "StridedRow", True)
    parts = []
    for a in range(first, stop, block_size):
        name = f"part{len(parts)}"
        parts.append(name)
        b = a + block_size
        yield f"""
private theorem {name} : Covered {m} {a} {b} := by
  refine progressionShort filtersOK splitsOK tilesOK (by decide)
    (by decide +kernel) (by decide +kernel) ?_
  decide +kernel"""
    while len(parts) > 1:
        parts = [f"(join {parts[i]} {parts[i+1]})" if i+1 < len(parts) else parts[i]
                 for i in range(0, len(parts), 2)]
    yield f"""
theorem covered : Covered {m} {first} {stop} :=
  {parts[0]}

theorem exclusion {{n : Nat}} (h : Clear n) (lo : {lower} < n)
    (hi : n ≤ {endpoint}) : False := by
  obtain ⟨i, rfl⟩ := dvd{m} h (by omega)
  exact covered i (by omega) (by omega) h

#print axioms covered
#print axioms exclusion
end Sieve.Band118Extension"""


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--blocks", type=int, default=BLOCKS)
    parser.add_argument("--block-log", type=int, choices=range(30, 36), default=BLOCK_LOG)
    args = parser.parse_args()
    print("\n".join(source(args.blocks, 1 << args.block_log)))
