"""Print an independent Lean exclusion immediately above the old bound."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
from generate_listed import LIMIT, render_interval

start = 4**19 + 1
stop = start + 2**32
print("""import ListedCover
namespace NextFour
open Sieve PowerCover PowerRelations Listed
set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false
def terms : List Nat := []""")
print(render_interval(4, 18, set(), start, start + LIMIT))
print(render_interval(4, 19, set(), start + LIMIT, stop))
print("""theorem excluded {n : Nat} (lo : 4^19 < n) (hi : n ≤ 4^19 + 2^32) :
    ¬ Relaxed 4 n ∧ ¬ Strict 4 n := by
  have band := Listed.join Band18.complete Band19.complete
  have h : ¬ Strict 4 n := by
    intro hn
    simpa [terms] using band n (by omega) (by omega) hn
  refine ⟨?_, h⟩
  intro hn
  rcases (A067528_iff n).mp hn with hs | h5 | h17
  · exact h hs
  · omega
  · omega
#print axioms excluded
end NextFour""")
