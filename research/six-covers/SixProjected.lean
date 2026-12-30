import ProjectionBounds

namespace ModularCovers.Six
open Four AnchorPattern
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 30000000

def anchor (r : Row) : Option Nat :=
  if r.2.2.contains 2 then
    r.2.1.find? fun p => decide (7 < p ∧ (r.1^2+1)%p = r.1%p)
  else none

def project (r : Row) := match anchor r with
  | none => r.2.1
  | some p => r.2.1.erase p

def projected := rows.map project

private def patterns : List (List Nat) := by
  run_tac Lean.Elab.Tactic.closeMainGoal `patterns (Lean.toExpr
    (((rows.filter fun r => (anchor r).isSome).map fun r => r.2.2).eraseDups))

private theorem patterns_ok :
    ∀ js ∈ patterns, js.Pairwise (fun i j => (i,j) ∈ pairKeys) := by decide +kernel

private def ready (r : Row) : Prop :=
  ∀ p ∈ (anchor r).toList, p ∈ r.2.1 ∧ 7 < p ∧ (r.1^2+1)%p = r.1%p ∧
    r.2.2 ∈ patterns


private theorem checked : ∀ r ∈ rows, ready r := by
  unfold ready
  decide +kernel

private theorem divides {b p j : Nat} (h : Hit b p j) : p ∣ productAt b j := by
  obtain ⟨k,hk,hkj,eq⟩ := h
  refine dvd_trans (Nat.dvd_of_mod_eq_zero
    (Nat.sub_mod_eq_zero_of_mod_eq eq)) (List.dvd_prod ?_)
  exact List.mem_map.mpr ⟨k-1,List.mem_range.mpr (by omega),by rw [Nat.sub_add_cancel hk]⟩

theorem projected_hits {S : Set Nat} {N : Nat} (bound : ∀ p ∈ S, p ≤ N)
    (u : ∀ c qs, GenuineSix c qs → ∃ p ∈ qs, p ∈ S) :
    ∀ e ∈ projected, ∃ p ∈ e, p ∈ S := by
  intro e he
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp he
  obtain ⟨gen,num,lo,pairs⟩ := row_facts hr
  have ok := checked _ hr
  unfold project
  cases eq : anchor r with
  | none => exact u _ _ gen
  | some p =>
    obtain ⟨mem,big,root,js⟩ := ok p (by simp [eq])
    obtain ⟨_,len,nd,pr,cov,_⟩ := gen
    have a := remove_anchor cov (pr p mem) big root
    refine forced bound u (by rw [List.length_erase_of_mem mem,len]) (nd.erase p)
      (fun q hq => pr q (List.mem_of_mem_erase hq)) a num lo
      (M := 65536) ((patterns_ok _ js).imp fun h => bounded h) ?_
    have sep := List.pairwise_map.mp pairs
    apply sep.imp
    intro i j h q prime hi hj
    have dv := Nat.dvd_gcd (divides hi) (divides hj)
    change Nat.gcd (productAt r.1 i) (productAt r.1 j) = 1 at h
    rw [h] at dv
    exact prime.not_dvd_one dv

#print axioms projected_hits
end ModularCovers.Six
