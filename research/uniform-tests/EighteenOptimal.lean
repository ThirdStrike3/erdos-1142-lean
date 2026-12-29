import EighteenLower
import TripleProof
import AnchorPattern

namespace ModularCovers.TestBound
open Periodic AnchorPattern

theorem anchor_slot {b p : Nat} (hp : p.Prime) (h : Four.Hit b p 2) :
    ∃ a ∈ anchors, ∀ j, Hit a j ↔ Four.Hit b p j := by
  by_cases big : 7 < p
  · obtain ⟨k,hk,l,e⟩ := h
    have root : b^2+1 ≡ b [MOD p] := by simpa [show k = 1 by omega] using e
    refine ⟨(4,13),by decide,fun j => ?_⟩
    exact (exact_pattern (p := 13) (b := 4) (j := j) (by decide) (by decide)
      (by decide)).trans (exact_pattern hp big root).symm
  have small : ∀ q ∈ List.range 8, Nat.Prime q → ∀ x ∈ List.range q,
      test (x,q) 2 = true → (x,q) ∈ anchors := by decide +kernel
  have a := small p (List.mem_range.mpr (by omega)) hp (b%p)
    (List.mem_range.mpr (Nat.mod_lt _ hp.pos)) ((test_iff _ _).mpr (at_iff.mpr h))
  exact ⟨atPrime b p,a,fun _ => at_iff⟩

theorem activate {b p i j : Nat} {ps : List Nat} (proper : Bool)
    (hb : 2 ≤ b) (hp : p ∈ ps) (pr : p.Prime) (early : Four.Hit b p i)
    (later : Four.Hit b p j) (lt : i < j) : Service proper b ps j := by
  obtain ⟨t,ht,ti,e⟩ := early
  obtain ⟨k,hk,kj,c⟩ := later
  refine ⟨p,hp,k,hk,kj,c,fun _ => ⟨pr.one_lt,?_⟩⟩
  have bp : 0 < b := by omega
  have l := Nat.pow_le_pow_right bp ti.le
  have d := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq e)
  have a := Nat.le_of_dvd (by omega : 0 < b^i+1-b^t) d
  have m := Nat.pow_le_pow_right bp (show i ≤ j-1 by omega)
  have n := Nat.pow_le_pow_right bp (show k ≤ j-1 by omega)
  have pow := Nat.mul_le_mul_left (b^(j-1)) hb
  rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ j)] at pow
  have : 0 < b^t := Nat.pow_pos bp
  omega

def optimalTests := tests.toFinset

theorem sufficient_of_check {ts : List Nat} (proper : Bool)
    (checked : anchors.all (initial ts) = true) (low : ∀ u ∈ ts, 2 ≤ u)
    (earlyTests : ∀ u ∈ [2,3,4,5,6,7,9], u ∈ ts) : Sufficient proper ts.toFinset := by
  intro b hb ps size _ pr passes
  have weak (t : Nat) (ht : t ∈ ts) : ∃ p ∈ ps, Four.Hit b p t := by
    obtain ⟨p,hp,k,hk,l,e,_⟩ := passes t (List.mem_toFinset.mpr ht) (low _ ht)
    exact ⟨p,hp,k,hk,l,e⟩
  obtain ⟨q,hq,h⟩ := weak 2 (earlyTests 2 (by decide))
  obtain ⟨a,ha,eq⟩ := anchor_slot (pr q hq) h
  have first : Active b ps a := fun j x => ⟨q,hq,(eq j).mp x,2,by decide,h⟩
  have avail : Pass ts b [a] (ps.erase q) := by
    intro t ht
    obtain ⟨p,hp,x⟩ := weak t ht
    by_cases e : p = q
    · subst p
      exact .inl ⟨a,by simp,(eq t).mpr x⟩
    · exact .inr ⟨p,(List.mem_erase_of_ne e).mpr hp,x⟩
  intro j hj
  by_cases early : j < 10
  · by_cases eight : j = 8
    · subst j
      have ok : ∀ s ∈ anchors, test s 8 = true := by decide +kernel
      exact activate proper hb hq (pr q hq) h ((eq 8).mp ((test_iff _ _).mp (ok a ha))) (by decide)
    · apply passes j _ hj
      apply List.mem_toFinset.mpr
      apply earlyTests
      simp
      omega
  have done := start checked pr (by rw [List.length_erase_of_mem hq]; omega)
    (fun _ hx => List.mem_of_mem_erase hx) ha first avail
  obtain ⟨p,hp,x,i,le,y⟩ := done j (by omega)
  exact activate proper hb hp (pr p hp) y x (by omega)

theorem sufficient (proper : Bool) : Sufficient proper optimalTests :=
  sufficient_of_check proper verified (by decide) (by decide)

theorem optimal (proper : Bool) :
    Sufficient proper optimalTests ∧ optimalTests.card = 18 ∧
    ∀ T : Finset Nat, Sufficient proper T → optimalTests.card ≤ T.card := by
  have sz : optimalTests.card = 18 := by
    unfold optimalTests
    rw [List.toFinset_card_of_nodup (by decide : tests.Nodup)]
    rfl
  exact ⟨sufficient proper,sz,fun _ h => sz.le.trans (eighteen_le h)⟩

#print axioms sufficient
#print axioms optimal
end ModularCovers.TestBound
