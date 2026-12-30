import FourBezout
import PeriodicSlots

namespace ModularCovers.TestBound
open Periodic

structure Table where
  i : Nat
  j : Nat
  ps : List Nat
  roots : List Slot
  certs : List (List Four.Cert)

private def tuples : List Nat → List Slot
  | x::p::l => (x,p)::tuples l
  | _ => []

private def ints (s : String) := (s.splitOn " ").filterMap String.toInt?
private def nums (s : String) := (s.splitOn " ").filterMap String.toNat?

def tables : List Table := ((include_str "triple-joint.txt").splitOn "\n").filterMap fun s =>
  match s.trimAscii.toString.splitOn ";" with
  | a::b::c::l =>
    let i := (nums a).headD 0
    let j := ((nums a)[1]?).getD 0
    let certs := l.map fun u =>
      let parts := u.splitOn ":"
      (ints (parts.headD ""), ints (parts[1]?.getD ""))
    some ⟨i,j,nums b,tuples (nums c),
      (List.range (i-1)).map fun k => (certs.drop (k*(j-1))).take (j-1)⟩
  | _ => none

private def summary := tables.map fun t => ((t.i,t.j),t.roots)

open Lean Elab Tactic in
def keys : List ((Nat × Nat) × List Slot) := by
  run_tac closeMainGoal `keys (toExpr summary)

private def chosen (i j : Nat) := keys.filter fun t => t.1 == (i,j)

def known (i j : Nat) : Bool := !(chosen i j).isEmpty

def roots (i j : Nat) := (chosen i j).flatMap Prod.snd

set_option maxHeartbeats 10000000 in
private theorem correct : keys = summary ∧ ∀ t ∈ tables, (∀ p ∈ t.ps, Nat.Prime p) ∧
    Four.tableOK t.ps t.i t.j t.certs = true ∧
    (∀ p ∈ t.ps, ∀ x ∈ List.range p, test (x,p) t.i = true →
      test (x,p) t.j = true → (x,p) ∈ t.roots) := by native_decide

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
  obtain ⟨t,mt,rfl⟩ := List.mem_map.mp mem
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (eq_of_beq h)
  obtain ⟨pr,ok,r⟩ := correct.2 t mt
  have h := Four.joint_of_table _ pr ok hp a c
  exact r p h (b%p) (List.mem_range.mpr (Nat.mod_lt b hp.pos))
    ((test_iff _ _).mpr (at_iff.mpr a)) ((test_iff _ _).mpr (at_iff.mpr c))

#print axioms joint
end ModularCovers.TestBound
