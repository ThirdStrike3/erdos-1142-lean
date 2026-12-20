import CoverGenuineClassification
import CoverAnchorMinimal
import CoverThreeAnchors
import CoverWithout57
import Mathlib.Data.Finset.Card

namespace ModularCovers

def HitsTriple (s : Finset Nat) (p q r : Nat) : Prop :=
  p ∈ s ∨ q ∈ s ∨ r ∈ s

/-- Sorting the three distinct primes gives the canonical representation of a cover. -/
def UniversalTripleSet (s : Finset Nat) : Prop :=
  ∀ {b p q r : Nat}, 2 ≤ b → p.Prime → q.Prime → r.Prime →
    p < q → q < r → NoPairCover b → Covers b [p,q,r] → HitsTriple s p q r

theorem universal357 : UniversalTripleSet {3,5,7} := by
  intro b p q r hb hp hq hr hpq hqr hn cover
  simpa [HitsTriple] using triple_meets_357 hp hq hr hpq hqr cover

/-- The completed cover classification makes a second resultant search unnecessary.
A cover missing both 5 and 7 occurs in the final branch, whose rows all contain 17. -/
theorem universal5717 : UniversalTripleSet {5,7,17} := by
  intro b p q r hb hp hq hr hpq hqr hn cover
  by_contra! missing
  rcases (show p ∉ ({5,7,17} : Finset Nat) ∧ q ∉ ({5,7,17} : Finset Nat) ∧
      r ∉ ({5,7,17} : Finset Nat) by simpa [HitsTriple, not_or] using missing)
    with ⟨np, nq, nr⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at np nq nr
  have cert := (genuine_triple_classification hb hp hq hr hpq hqr hn).mp cover
  simp only [genuineTripleCertificate, if_neg np.1, if_neg nq.1, if_neg nr.1,
    if_neg np.2.1, if_neg nq.2.1, if_neg nr.2.1] at cert
  obtain ⟨_, m, row⟩ := cert
  have all : without57Rows.all (fun t => t.1 == 17) = true := by decide +kernel
  exact nq.2.2 (beq_iff_eq.mp (List.all_eq_true.mp all _ row))

private theorem noPair_of_not_twoBase {b : Nat} (hb : 2 ≤ b) (h : ¬ TwoBase b) :
    NoPairCover b := by
  intro p q hp hq cover
  exact h (two_base hb hp hq cover)

private theorem noPair66 : NoPairCover 66 :=
  noPair_of_not_twoBase (by decide) (by unfold TwoBase Base35 Base57; decide)

private theorem h66 : Covers 66 [7,23,29] := by
  apply (genuine_triple_classification (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
    noPair66).mpr
  change sevenCertificate 66 23 29
  exact ⟨by decide, by decide, Or.inr ⟨4669, Or.inl (by decide +kernel)⟩⟩

private theorem noPair127 : NoPairCover 127 :=
  noPair_of_not_twoBase (by decide) (by unfold TwoBase Base35 Base57; decide)

private theorem h127 : Covers 127 [5,13,19] := by
  apply (genuine_triple_classification (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
    noPair127).mpr
  change fiveCertificate 127 13 19
  unfold fiveCertificate ProperWitness
  decide +kernel

private theorem noPair1304 : NoPairCover 1304 :=
  noPair_of_not_twoBase (by decide) (by unfold TwoBase Base35 Base57; decide)

private theorem h1304 : Covers 1304 [3,17,41] := by
  apply (genuine_triple_classification (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
    noPair1304).mpr
  change 3 = 3 ∧ ∃ m, (17,41,m,1304%m) ∈ without57Rows
  exact ⟨rfl, 2091, by decide +kernel⟩

private def a (i : Fin 3) : Nat := [3,17,23][i.val]'i.isLt
private def b (i : Fin 3) : Nat := [5,11,31][i.val]'i.isLt
private def c (i : Fin 3) : Nat := [7,13,19][i.val]'i.isLt

private def choice (i j k : Fin 3) : Finset Nat := {a i,b j,c k}

private theorem choice_card (i j k : Fin 3) : (choice i j k).card = 3 :=
  (by decide +kernel : ∀ i j k : Fin 3, (choice i j k).card = 3) i j k

private theorem anchors {s : Finset Nat} (h : UniversalTripleSet s) :
    ∃ i j k : Fin 3, choice i j k ⊆ s := by
  have first : HitsTriple s 3 17 23 :=
    h (b := 266) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (fun _ _ => no_pair266 (by decide)) (covers266 (by decide))
  have second : HitsTriple s 5 11 31 :=
    h (b := 57) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (fun _ _ => no_pair57) covers57
  have third : HitsTriple s 7 13 19 :=
    h (b := 89) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (fun _ _ => no_pair89) covers89
  have ae : ∃ i : Fin 3, a i ∈ s := by
    rcases first with e | e | e
    · exact ⟨0,e⟩
    · exact ⟨1,e⟩
    · exact ⟨2,e⟩
  have be : ∃ i : Fin 3, b i ∈ s := by
    rcases second with e | e | e
    · exact ⟨0,e⟩
    · exact ⟨1,e⟩
    · exact ⟨2,e⟩
  have ce : ∃ i : Fin 3, c i ∈ s := by
    rcases third with e | e | e
    · exact ⟨0,e⟩
    · exact ⟨1,e⟩
    · exact ⟨2,e⟩
  obtain ⟨i, hi⟩ := ae
  obtain ⟨j, hj⟩ := be
  obtain ⟨k, hk⟩ := ce
  refine ⟨i,j,k,?_⟩
  intro p mem
  simp only [choice, Finset.mem_insert, Finset.mem_singleton] at mem
  rcases mem with rfl | rfl | rfl
  · exact hi
  · exact hj
  · exact hk

theorem universal_card_lower {s : Finset Nat} (h : UniversalTripleSet s) : 3 ≤ s.card := by
  obtain ⟨i,j,k,sub⟩ := anchors h
  exact (choice_card i j k) ▸ Finset.card_le_card sub

private theorem exhaustive : ∀ i j k : Fin 3,
    HitsTriple (choice i j k) 7 23 29 →
    HitsTriple (choice i j k) 3 17 41 →
    HitsTriple (choice i j k) 5 13 19 →
    choice i j k = {3,5,7} ∨ choice i j k = {5,7,17} := by
  unfold HitsTriple
  decide +kernel

/-- The only minimum universal sets for genuine three-prime covers. -/
theorem optimal_universal_iff (s : Finset Nat) :
    (UniversalTripleSet s ∧ s.card = 3) ↔ s = {3,5,7} ∨ s = {5,7,17} := by
  constructor
  · rintro ⟨u, card⟩
    obtain ⟨i,j,k,sub⟩ := anchors u
    have eq : choice i j k = s :=
      Finset.eq_of_subset_of_card_le sub (by rw [card, choice_card])
    rw [← eq] at u ⊢
    exact exhaustive i j k
      (u (b := 66) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        noPair66 h66)
      (u (b := 1304) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        noPair1304 h1304)
      (u (b := 127) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        noPair127 h127)
  · rintro (rfl | rfl)
    · exact ⟨universal357, by decide +kernel⟩
    · exact ⟨universal5717, by decide +kernel⟩

/-- Equivalently, the two listed sets minimize cardinality among all universal sets. -/
theorem minimum_universal_iff (s : Finset Nat) :
    (UniversalTripleSet s ∧ ∀ t : Finset Nat, UniversalTripleSet t → s.card ≤ t.card) ↔
    s = {3,5,7} ∨ s = {5,7,17} := by
  rw [← optimal_universal_iff]
  constructor
  · rintro ⟨h, minimum⟩
    have upper : s.card ≤ 3 := by simpa using minimum _ universal357
    exact ⟨h, Nat.le_antisymm upper (universal_card_lower h)⟩
  · rintro ⟨h, card⟩
    exact ⟨h, fun _ u => card.symm ▸ universal_card_lower u⟩

-- This set hits the three disjoint anchors but misses the cover at 1304.
example : ¬ UniversalTripleSet {5,7,23} := by
  intro h
  have hit := h (b := 1304) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) noPair1304 h1304
  simp [HitsTriple] at hit

#print axioms universal357
#print axioms universal5717
#print axioms universal_card_lower
#print axioms optimal_universal_iff
#print axioms minimum_universal_iff

end ModularCovers
