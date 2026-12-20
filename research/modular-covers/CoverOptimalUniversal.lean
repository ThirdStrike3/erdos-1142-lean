import CoverAnchorMinimal
import CoverSevenFinite
import CoverWithout57Complete
import CoverWitnessForcing
import Mathlib.Data.Set.Card
import Mathlib.Data.Finset.Sort

namespace ModularCovers

/-- A set of primes meeting every genuine three-prime cover. The primes
of a cover may occur in any order. Genuineness excludes *all* prime
pairs at the same base, including pairs using other primes. -/
def Universal (S : Set ℕ) : Prop :=
  (∀ p ∈ S, Nat.Prime p) ∧
  ∀ b p q r : ℕ, 2 ≤ b → p.Prime → q.Prime → r.Prime →
    p ≠ q → p ≠ r → q ≠ r → NoPairCover b → Covers b [p,q,r] →
    p ∈ S ∨ q ∈ S ∨ r ∈ S

/-- Minimum cardinality among all universal sets. Extended cardinality
allows infinite competitors and assigns them size infinity. -/
def MinimumUniversal (S : Set ℕ) : Prop :=
  Universal S ∧ ∀ T : Set ℕ, Universal T → S.encard ≤ T.encard

private theorem sorted_three {S : Set ℕ} (h : S.encard = 3) :
    ∃ x y z, x < y ∧ y < z ∧ S = {x, y, z} := by
  have hf := Set.finite_of_encard_eq_coe (k := 3) h
  have hc : hf.toFinset.card = 3 := by
    rw [hf.encard_eq_coe_toFinset_card] at h
    exact_mod_cast h
  obtain ⟨x,y,z,e⟩ := List.length_eq_three.mp
    ((Finset.length_sort (s := hf.toFinset) (· ≤ ·)).trans hc)
  have lt := hf.toFinset.sortedLT_sort.pairwise
  rw [e] at lt
  simp at lt
  refine ⟨x,y,z,by tauto,by tauto,?_⟩
  ext p
  have hm := Finset.mem_sort (s := hf.toFinset) (· ≤ ·) (a := p)
  rw [e] at hm
  simpa using hm.symm

private theorem three {x y z : ℕ} (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    ({x, y, z} : Set ℕ).encard = 3 :=
  Set.encard_eq_three.mpr ⟨x,y,z,xy,xz,yz,rfl⟩

/-- Both proposed sets meet even covers at bases admitting a prime pair.
Only the case avoiding 5 and 7 needs the classification table. -/
theorem triple_meets_both {b p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (hc : Covers b [p,q,r]) :
    (p ∈ ({3,5,7} : Set ℕ) ∨ q ∈ ({3,5,7} : Set ℕ) ∨ r ∈ ({3,5,7} : Set ℕ)) ∧
    (p ∈ ({5,7,17} : Set ℕ) ∨ q ∈ ({5,7,17} : Set ℕ) ∨ r ∈ ({5,7,17} : Set ℕ)) := by
  obtain ⟨x,y,z,xy,yz,e⟩ := sorted_three (three hpq hpr hqr)
  have mem (t : ℕ) : t ∈ [p,q,r] ↔ t ∈ [x,y,z] := by
    simpa using Set.ext_iff.mp e t
  have prime (t : ℕ) (ht : t ∈ [x,y,z]) : t.Prime := by
    have := (mem t).mpr ht
    simp at this
    rcases this with rfl | rfl | rfl <;> assumption
  have hits : 5 ∈ [x,y,z] ∨ 7 ∈ [x,y,z] ∨ (3 ∈ [x,y,z] ∧ 17 ∈ [x,y,z]) := by
    by_cases h5 : 5 ∈ [x,y,z]
    · exact .inl h5
    by_cases h7 : 7 ∈ [x,y,z]
    · exact .inr (.inl h7)
    simp at h5 h7
    have cov := covers_mono (fun t ht => (mem t).mp ht) hc
    obtain ⟨hx,m,row⟩ := (covers_without57_iff (prime x (by simp)) (prime y (by simp))
      (prime z (by simp)) xy yz (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)).mp cov
    have hy : y = 17 := by
      have all17 : ∀ a ∈ without57Rows, a.1 = 17 := by
        simp [without57Rows]
      exact all17 _ row
    simp [hx, hy]
  rw [← mem, ← mem, ← mem, ← mem] at hits
  simp at hits ⊢
  grind

theorem universal_357 : Universal {3,5,7} := by
  constructor
  · intro p h
    simp at h
    rcases h with rfl | rfl | rfl <;> decide
  · intro b p q r _ hp hq hr hpq hpr hqr _ hc
    exact (triple_meets_both hp hq hr hpq hpr hqr hc).1

theorem universal_5717 : Universal {5,7,17} := by
  constructor
  · intro p h
    simp at h
    rcases h with rfl | rfl | rfl <;> decide
  · intro b p q r _ hp hq hr hpq hpr hqr _ hc
    exact (triple_meets_both hp hq hr hpq hpr hqr hc).2

/-- The pair classification rules out every prime pair at a witness base.
The finite conditions are checked independently of the cover proof. -/
private theorem hitOfCover {S : Set ℕ} (u : Universal S) {b p q r : ℕ}
    (cov : Covers b [p,q,r])
    (check : 2 ≤ b ∧ p.Prime ∧ q.Prime ∧ r.Prime ∧
      p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ ¬ TwoBase b) : p ∈ S ∨ q ∈ S ∨ r ∈ S := by
  obtain ⟨hb,hp,hq,hr,hpq,hpr,hqr,bad⟩ := check
  exact u.2 b p q r hb hp hq hr hpq hpr hqr
    (fun _ _ hx hy hc => bad (two_base hb hx hy hc)) cov

private theorem firstThree {S : Set ℕ} (u : Universal S) :
    (3 ∈ S ∨ 17 ∈ S ∨ 23 ∈ S) ∧ (5 ∈ S ∨ 11 ∈ S ∨ 31 ∈ S) ∧
    (7 ∈ S ∨ 13 ∈ S ∨ 19 ∈ S) := by
  refine ⟨hitOfCover u (covers266 (b := 266) rfl) ?_, hitOfCover u covers57 ?_,
    hitOfCover u covers89 ?_⟩ <;>
    unfold TwoBase Base35 Base57 <;> decide

private theorem lastThree {S : Set ℕ} (u : Universal S) :
    (7 ∈ S ∨ 23 ∈ S ∨ 29 ∈ S) ∧ (3 ∈ S ∨ 17 ∈ S ∨ 41 ∈ S) ∧
    (5 ∈ S ∨ 13 ∈ S ∨ 19 ∈ S) := by
  have c66 : Covers 66 [7,23,29] :=
    covers_of_sevenFiniteRows (m := 4669) (by unfold sevenFiniteRows; decide +kernel)
  have c1304 : Covers 1304 [3,17,41] :=
    covers_of_without57Rows (m := 2091) (by unfold without57Rows; decide +kernel)
  have c127 : Covers 127 [5,13,19] :=
    cover_of_fiveAuxiliaryRow (by decide) (by decide) (by unfold ProperWitness; decide)
      (by unfold fiveAuxiliaryRows; decide +kernel)
  refine ⟨hitOfCover u c66 ?_, hitOfCover u c1304 ?_, hitOfCover u c127 ?_⟩ <;>
    unfold TwoBase Base35 Base57 <;> decide

private theorem chooseHit {S : Set ℕ} {p q r : ℕ} (h : p ∈ S ∨ q ∈ S ∨ r ∈ S) :
    ∃ a ∈ S, a = p ∨ a = q ∨ a = r := by
  rcases h with h | h | h
  · exact ⟨p,h,by simp⟩
  · exact ⟨q,h,by simp⟩
  · exact ⟨r,h,by simp⟩

/-- The first three covers are disjoint, hence require three elements. -/
theorem Universal.three_le {S : Set ℕ} (u : Universal S) : 3 ≤ S.encard := by
  obtain ⟨h₁,h₂,h₃⟩ := firstThree u
  obtain ⟨a,ha,ea⟩ := chooseHit h₁
  obtain ⟨b,hb,eb⟩ := chooseHit h₂
  obtain ⟨c,hc,ec⟩ := chooseHit h₃
  have sub : ({a,b,c} : Set ℕ) ⊆ S := by
    intro t ht
    simp at ht
    rcases ht with rfl | rfl | rfl <;> assumption
  have size : ({a,b,c} : Set ℕ).encard = 3 := three (by omega) (by omega) (by omega)
  exact size.symm.trans_le (Set.encard_mono sub)

private theorem asRow {x y z a b c : ℕ}
    (h : a ∈ ({x,y,z} : Set ℕ) ∨ b ∈ ({x,y,z} : Set ℕ) ∨ c ∈ ({x,y,z} : Set ℕ)) :
    meetsRow x y z a b c := by
  simp [meetsRow] at h ⊢
  grind

/-- Complete classification, with no cardinality or finiteness assumption
on the candidate. The upper bound follows by comparison with {3,5,7}. -/
theorem minimum_universal_iff (S : Set ℕ) :
    MinimumUniversal S ↔ S = {3,5,7} ∨ S = {5,7,17} := by
  have c₁ : ({3,5,7} : Set ℕ).encard = 3 := three (by decide) (by decide) (by decide)
  have c₂ : ({5,7,17} : Set ℕ).encard = 3 := three (by decide) (by decide) (by decide)
  constructor
  · rintro ⟨u, least⟩
    have size := le_antisymm ((least _ universal_357).trans_eq c₁) u.three_le
    obtain ⟨x,y,z,xy,yz,rfl⟩ := sorted_three size
    obtain ⟨a,b,c⟩ := firstThree u
    obtain ⟨d,e,f⟩ := lastThree u
    rcases six_witness_forcing xy yz (asRow a) (asRow b) (asRow c)
      (asRow d) (asRow e) (asRow f) with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨universal_357, fun _ u => c₁.trans_le u.three_le⟩
    · exact ⟨universal_5717, fun _ u => c₂.trans_le u.three_le⟩

-- Dropping the base-266 test would let this triple through the other five.
example : ¬ Universal {5,7,41} := by
  intro u
  have h := (firstThree u).1
  simp at h

-- Universality alone does not imply minimum cardinality.
example : Universal {3,5,7,17} ∧ ¬ MinimumUniversal {3,5,7,17} := by
  constructor
  · constructor
    · intro p hp
      simp at hp
      rcases hp with rfl | rfl | rfl | rfl <;> decide
    · intro b p q r hb hp hq hr hpq hpr hqr hn hc
      have h := universal_357.2 b p q r hb hp hq hr hpq hpr hqr hn hc
      simp at h ⊢
      tauto
  · rw [minimum_universal_iff]
    rintro (h | h)
    · have := Set.ext_iff.mp h 17
      simp at this
    · have := Set.ext_iff.mp h 3
      simp at this

#print axioms triple_meets_both
#print axioms universal_357
#print axioms universal_5717
#print axioms Universal.three_le
#print axioms minimum_universal_iff

end ModularCovers
