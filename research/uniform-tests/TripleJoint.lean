import LinearRoots
import PeriodicSlots

namespace ModularCovers.TestBound
open Periodic LinearRoots

private def parsed := LinearRoots.parse (include_str "triple-joint.txt")

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000
open Lean Elab Tactic in
noncomputable def tables : List (Key × Data) := by
  run_tac closeMainGoal `tables (toExpr parsed)

private def summary := parsed.map Prod.fst

open Lean Elab Tactic in
def keys : List ((Nat × Nat) × List Slot) := by
  run_tac closeMainGoal `keys (toExpr summary)

private def chosen (i j : Nat) := keys.filter fun t => t.1 == (i,j)

def known (i j : Nat) : Bool := !(chosen i j).isEmpty

def roots (i j : Nat) := (chosen i j).flatMap Prod.snd

private theorem correct : keys = tables.map Prod.fst ∧ tables.all (fun t => validate t.1 t.2) = true := by
  decide +kernel

def atPrime (b p : Nat) : Slot := (b%p,p)

theorem at_iff {b p j : Nat} : Hit (atPrime b p) j ↔ Four.Hit b p j := by
  have e := Nat.mod_modEq b p
  constructor
  · rintro ⟨k,hk,l,h⟩
    exact ⟨k,hk,l,((e.pow j).symm.add_right 1).trans (h.trans (e.pow k))⟩
  · rintro ⟨k,hk,l,h⟩
    exact ⟨k,hk,l,((e.pow j).add_right 1).trans (Nat.ModEq.trans h (e.pow k).symm)⟩

theorem joint {b p i j : Nat} (hp : p.Prime) (key : known i j)
    (a : Four.Hit b p i) (c : Four.Hit b p j) : atPrime b p ∈ roots i j := by
  obtain ⟨t,ht⟩ : ∃ t, t ∈ chosen i j := by
    unfold known at key
    cases e : chosen i j with
    | nil => simp [e] at key
    | cons t l => exact ⟨t,by simp⟩
  refine List.mem_flatMap.mpr ⟨t,ht,?_⟩
  obtain ⟨mem,h⟩ := List.mem_filter.mp ht
  rw [correct.1] at mem
  obtain ⟨⟨⟨⟨u,v⟩,rs⟩,cs⟩,mt,rfl⟩ := List.mem_map.mp mem
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (eq_of_beq h)
  exact sound (key := ((u,v),rs)) hp a c (List.all_eq_true.mp correct.2 _ mt)

#print axioms joint
end ModularCovers.TestBound
