"""Build a disposable early-band variant. Run from the project root."""
from pathlib import Path
import sys
out = Path(sys.argv[1])
out.mkdir(parents=True, exist_ok=True)
src = Path('generate.py').read_text()
seg = Path('Segment.lean').read_text()
a,b = seg.index('/-- Residues'), seg.index('/-- One periodic')
src = src.replace('theorem keep',seg[a:b]+'theorem keep')
src = src.replace('check m p K z c','maskOK m p K z c').replace('passes h hp ht hc','maskPass h ht hc').replace('{code(m,p,K)}','{pow(m,-1,p)}')
(out/'generate.py').write_text(src)
(out/'Segment.lean').write_text(seg[:a]+seg[b:])
for file in ['Sieve.lean','search.py']:
    (out/file).write_bytes(Path(file).read_bytes())
# Second variant shares the upper index proof across all filters.
if '--bounds' in sys.argv:
    src = src.replace('(hp : 1 < p) ', '').replace(
        '(by decide) (by omega) (by omega) (by decide +kernel)',
        '(Nat.lt_of_le_of_lt (by decide) lo) (Nat.lt_of_lt_of_le ib (by decide)) (by decide +kernel)')
    src = src.replace('  have b0 := inside','  have ib : i < {b} := by omega\n  have b0 := inside')
    (out/'generate.py').write_text(src)
