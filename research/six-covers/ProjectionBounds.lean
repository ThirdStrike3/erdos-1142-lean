import SixReplacement

namespace ModularCovers.Six
open Four AnchorPattern
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

private def lines := ((include_str "joint.txt").splitOn "\n").map fun s => s.trimAscii.toString
private def parse (s : String) := (s.splitOn " ").filterMap String.toInt?
private def tables := lines.tail.filterMap fun s =>
  let parts := s.splitOn ";"
  match ((parts.headD "").splitOn " ").filterMap String.toNat? with
  | [j,h] =>
    let cs := parts.tail.map fun c =>
      let t := c.splitOn ":"
      (parse (t.headD ""), parse (t[1]?.getD ""))
    some ((j,h),(List.range (j-1)).map fun i => (cs.drop (i*(h-1))).take (h-1))
  | _ => none

private abbrev Entry := (Nat × Nat) × List (List Cert)
private def valid (t : Entry) : Bool :=
  let j := t.1.1
  let h := t.1.2
  (List.range (j-1)).all fun i => (List.range (h-1)).all fun l =>
    let w := combo j h (i+1) (l+1) ((t.2[i]?.getD [])[l]?.getD ([],[]))
    w.tail.all (· == 0) && decide (0 < (w.headD 0).natAbs ∧ (w.headD 0).natAbs ≤ 65536)

private theorem boundOf (t : Entry) (ok : valid t) : Bounded 65536 t.1.1 t.1.2 := by
  rintro p b _ ⟨k,hk,lt,a⟩ ⟨l,hl,lt',e⟩
  have v := List.all_eq_true.mp (List.all_eq_true.mp ok (k-1)
    (List.mem_range.mpr (by omega))) (l-1) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel hk, Nat.sub_add_cancel hl] at v
  simp only [Bool.and_eq_true,decide_eq_true_eq] at v
  have dv := combo_dvd ((t.2[k-1]?.getD [])[l-1]?.getD ([],[])) a e
  rw [constant _ _ v.1] at dv
  exact (Nat.le_of_dvd v.2.1 (Int.natAbs_dvd_natAbs.mpr dv)).trans v.2.2

private structure Batch where
  pairs : List (Nat × Nat)
  ok : ∀ ij ∈ pairs, Bounded 65536 ij.1 ij.2

private theorem certifyPairs (pairs : List (Nat × Nat)) (cs : List Entry)
    (h : pairs = cs.map Prod.fst ∧ cs.all valid = true) :
    ∀ ij ∈ pairs, Bounded 65536 ij.1 ij.2 := by
  rw [h.1]
  intro ij mem
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp mem
  exact boundOf t (List.all_eq_true.mp h.2 _ ht)

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 30000000

open Lean Elab Tactic Command in
elab "bound_block " name:ident start:num size:num : command => do
  let data := mkIdent (name.getId.appendAfter "Data")
  let keys := mkIdent (name.getId.appendAfter "Keys")
  elabCommand (← `(private noncomputable def $data : List Entry := by
    run_tac closeMainGoal `coefficients (toExpr ((tables.drop $start).take $size))))
  elabCommand (← `(private def $keys : List (Nat × Nat) := by
    run_tac closeMainGoal `keys (toExpr (((tables.drop $start).take $size).map Prod.fst))))
  elabCommand (← `(private def $name : Batch :=
    ⟨$keys, certifyPairs $keys $data (by decide +kernel)⟩))

bound_block b0 0 27
bound_block b27 27 13
bound_block b40 40 9
bound_block b49 49 7
bound_block b56 56 6
bound_block b62 62 6
bound_block b68 68 4
bound_block b72 72 4
bound_block b76 76 3
bound_block b79 79 3
bound_block b82 82 2
bound_block b84 84 2
bound_block b86 86 1

private def batches := [b0, b27, b40, b49, b56, b62, b68, b72, b76, b79, b82, b84, b86]

def pairKeys := batches.flatMap Batch.pairs

theorem bounded {i j : Nat} (h : (i,j) ∈ pairKeys) : Bounded 65536 i j := by
  obtain ⟨batch,_,m⟩ := List.mem_flatMap.mp h
  exact batch.ok _ m

#print axioms bounded
end ModularCovers.Six
