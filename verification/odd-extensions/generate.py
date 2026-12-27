"""Regenerate the two interval extensions, using one fewer power at the boundary."""
from pathlib import Path
import sys

out = Path(__file__).resolve().parent
sys.path.insert(0, str(out.parents[1]))
from generate_ternary import interval_data, render
from generate_listed import render_interval

header = """import ListedCover
namespace NextOdd
open Sieve PowerCover PowerRelations Listed
set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false
def terms : List Nat := []
"""
lo = 3**45 + 1
stop = lo + 2**61
wheel, tiles, hits, width = interval_data(44, lo, stop)
three = render(3, 44, lo, stop, wheel, tiles, width, hits=hits)
lo = 5**20 + 1
five = render_interval(5, 19, set(), lo, lo + 2**40)
footer = """
theorem excluded3 {n : Nat} (lo : 3^45 < n) (hi : n ≤ 3^45 + 2^61) :
    ¬ Relaxed 3 n ∧ ¬ Strict 3 n := by
  have h : ¬ Relaxed 3 n := Band44.empty n (by omega) (by omega)
  exact ⟨h, fun hs => h ((base3_iff n).mpr (.inl hs))⟩

theorem excluded5 {n : Nat} (lo : 5^20 < n) (hi : n ≤ 5^20 + 2^40) :
    ¬ Relaxed 5 n ∧ ¬ Strict 5 n := by
  have h : ¬ Strict 5 n := by
    intro hn
    simpa [terms] using Band19.complete n (by omega) (by omega) hn
  refine ⟨?_, h⟩
  intro hn
  rcases (base5_iff n).mp hn with hs | h6
  · exact h hs
  · omega

#print axioms excluded3
#print axioms excluded5
end NextOdd
"""
(out / "NextOdd.lean").write_text("\n".join([header, three, five, footer]),
                                  encoding="utf-8", newline="\n")
