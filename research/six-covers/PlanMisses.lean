import PlanSound
namespace ModularCovers.Sieve.Plan
set_option maxRecDepth 24000
set_option maxHeartbeats 32000000
set_option Elab.async false

private def raw : Misses :=
  ((include_str "misses.txt").splitOn "\n").map fun line =>
    (line.splitOn ";").map fun s => (s.trimAscii.toString.splitOn " ").filterMap String.toNat?

open Lean Elab Tactic in
noncomputable def misses : Misses := by
  run_tac closeMainGoal `misses (toExpr raw)

private theorem splitCheck {α : Type} {f : α → Bool} {l : List α} (n : Nat)
    (h : (l.take n).all f) (t : (l.drop n).all f) : l.all f := by
  have e := List.take_append_drop n l
  exact e ▸ (show (l.take n ++ l.drop n).all f = true by rw [List.all_append,h,t];rfl)

theorem misses_ok : (pairs misses).all correct := by
  apply splitCheck 4
  · decide +kernel
  apply splitCheck 4
  · decide +kernel
  apply splitCheck 4
  · decide +kernel
  apply splitCheck 4
  · decide +kernel
  apply splitCheck 4
  · decide +kernel
  apply splitCheck 4
  · decide +kernel
  apply splitCheck 4
  · decide +kernel
  apply splitCheck 4
  · decide +kernel
  apply splitCheck 4
  · decide +kernel
  apply splitCheck 4
  · decide +kernel
  apply splitCheck 4
  · decide +kernel
  apply splitCheck 4
  · decide +kernel
  apply splitCheck 4
  · decide +kernel
  apply splitCheck 4
  · decide +kernel
  apply splitCheck 4
  · decide +kernel
  apply splitCheck 4
  · decide +kernel
  apply splitCheck 4
  · decide +kernel
  apply splitCheck 4
  · decide +kernel
  apply splitCheck 4
  · decide +kernel
  apply splitCheck 4
  · decide +kernel
  apply splitCheck 4
  · decide +kernel
  apply splitCheck 4
  · decide +kernel
  apply splitCheck 4
  · decide +kernel
  apply splitCheck 4
  · decide +kernel
  apply splitCheck 4
  · decide +kernel
  apply splitCheck 4
  · decide +kernel
  apply splitCheck 4
  · decide +kernel
  apply splitCheck 4
  · decide +kernel
  decide +kernel

#print axioms misses_ok
end ModularCovers.Sieve.Plan
