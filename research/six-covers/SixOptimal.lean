import SixNecessary
import SixFinite
import SieveSound
import AnchorPattern

namespace ModularCovers.Six

open AnchorPattern

theorem all_meet {a : List Nat} (ha : a ∈ answers) {b : Nat} {ps : List Nat}
    (size : ps.length ≤ 6) (nd : ps.Nodup)
    (pr : ∀ p ∈ ps, Nat.Prime p) (cov : Covers b ps) :
    ∃ p ∈ ps, p ∈ a := by
  by_contra no
  have avoid : ∀ p ∈ ps, p ∉ a := fun p h x => no ⟨p,h,x⟩
  obtain ⟨q,hq,k,hk,l,e,_⟩ := cov 2 (by decide)
  have root : b^2+1 ≡ b [MOD q] := by simpa [show k = 1 by omega] using e
  have big : 7 < q := by
    by_contra! small
    have only : ∀ p ∈ List.range 8, Nat.Prime p → ∀ x ∈ List.range p,
        (x^2+1)%p = x%p → p = 3 ∨ p = 7 := by decide +kernel
    have z := Nat.mod_modEq b q
    have eq := ((z.pow 2).add_right 1).trans (root.trans z.symm)
    have mem : ∀ t ∈ answers, 3 ∈ t ∧ 7 ∈ t := by decide +kernel
    apply avoid q hq
    rcases only q (List.mem_range.mpr (by omega)) (pr q hq) (b%q)
        (List.mem_range.mpr (Nat.mod_lt _ (pr q hq).pos)) eq with rfl|rfl
    · exact (mem a ha).1
    · exact (mem a ha).2
  apply Sieve.impossible (b := b) (ps := ps.erase q) Sieve.checked ha
    (by rw [List.length_erase_of_mem hq]; omega) (nd.erase q)
    (fun _ h => pr _ (List.mem_of_mem_erase h)) (by simp)
    (fun _ h => avoid _ (List.mem_of_mem_erase h))
  intro i hi _
  have tests : ∀ t ∈ Sieve.codes, 2 ≤ Sieve.exponent t ∧ ¬ Pattern (Sieve.exponent t) := by
    unfold Pattern
    decide +kernel
  obtain ⟨lo,miss⟩ := tests i hi
  obtain ⟨p,hp,t,ht,lt,x,_⟩ := cov _ lo
  have w : Four.Hit b p (Sieve.exponent i) := ⟨t,ht,lt,x⟩
  have ne : p ≠ q := by
    rintro rfl
    exact miss ((exact_pattern (pr p hq) big root).mp w)
  exact ⟨p,(List.mem_erase_of_ne ne).mpr hp,w⟩

def Strong (S : Set Nat) : Prop :=
  (∀ p ∈ S, Nat.Prime p) ∧ ∀ b (ps : List Nat), ps.length ≤ 6 →
    ps.Nodup → (∀ p ∈ ps, Nat.Prime p) → Covers b ps → ∃ p ∈ ps, p ∈ S

def Minimum (P : Set Nat → Prop) (S : Set Nat) : Prop :=
  P S ∧ ∀ T, P T → S.encard ≤ T.encard

theorem strong_universal {S : Set Nat} (s : Strong S) : Universal S := by
  refine ⟨s.1,?_⟩
  rintro b ps ⟨_,len,nd,pr,cov,_⟩
  exact s.2 _ _ len.le nd pr cov

theorem listed_strong {S : Set Nat} (h : Listed S) : Strong S := by
  obtain ⟨a,ha,rfl⟩ := h
  refine ⟨fun p hp => (answer_spec.2.1 _ ha).2.2 p (List.mem_toFinset.mp hp),?_⟩
  intro b ps size nd pr cov
  obtain ⟨p,hp,x⟩ := all_meet ha size nd pr cov
  exact ⟨p,hp,List.mem_toFinset.mpr x⟩

theorem attained : ∃ S, Strong S ∧ S.encard = 22 := by
  obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil answers
    (show answers ≠ [] by intro h; have := answer_spec.1; simp [h] at this)
  have h : Listed (↑a.toFinset : Set Nat) := ⟨a,ha,rfl⟩
  exact ⟨_,listed_strong h,listed_size h⟩

theorem characterize (P : Set Nat → Prop) (lo : ∀ S, P S → Universal S)
    (hi : ∀ S, Strong S → P S) (S : Set Nat) : Minimum P S ↔ Listed S := by
  constructor
  · rintro ⟨p,least⟩
    obtain ⟨T,t,sz⟩ := attained
    exact necessary (lo S p) ((least T (hi _ t)).trans sz.le)
  · intro h
    exact ⟨hi _ (listed_strong h),fun T t => (listed_size h).le.trans (twenty_two_le (lo T t))⟩

theorem minimum_universal_iff (S : Set Nat) : Minimum Universal S ↔ Listed S :=
  characterize Universal (fun _ h => h) (fun _ h => strong_universal h) S

theorem minimum_strong_iff (S : Set Nat) : Minimum Strong S ↔ Listed S :=
  characterize Strong (fun _ h => strong_universal h) (fun _ h => h) S

def minimizers : Finset (Finset Nat) := (answers.map List.toFinset).toFinset

theorem seventeen : minimizers.card = 17 := by
  have nd : (answers.map List.toFinset).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    apply answer_spec.2.2.imp
    rintro a b ⟨p,ha,hb⟩ eq
    have h := List.mem_toFinset.mpr ha
    rw [eq] at h
    exact hb (List.mem_toFinset.mp h)
  rw [minimizers,List.toFinset_card_of_nodup nd,List.length_map]
  exact answer_spec.1

theorem exact_list (S : Set Nat) :
    Listed S ↔ ∃ f ∈ minimizers, (↑f : Set Nat) = S := by
  simp [minimizers,Listed]

#print axioms seventeen
#print axioms all_meet
#print axioms minimum_universal_iff
#print axioms minimum_strong_iff
end ModularCovers.Six
