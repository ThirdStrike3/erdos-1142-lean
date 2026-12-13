import CoverSevenResidualCheck
import CoverSevenBounds
import CoverSevenResidual3_1
import CoverSevenResidual3_2
import CoverSevenResidual4_1
import CoverSevenResidual4_2
import CoverSevenResidual4_3

namespace ModularCovers

set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

private theorem residual23 {b q l : Nat} (hc : Covers b [7,23,q]) (h7 : b%7 = 3 ∨ b%7 = 5)
    (hq : q.Prime) (hq5 : q ≠ 5) (hq7 : q ≠ 7) (hne : 23 ≠ q)
    (hr : b%23 ∈ [15,20]) (w4 : ProperWitness b q 4 l) :
    (q = 13 ∧ b%13 ∈ [2,6,7,11]) ∨
      ∃ m, (23,q,m,b%m) ∈ sevenFiniteRows ∨ (q,23,m,b%m) ∈ sevenFiniteRows := by
  have w33 : ∃ k, ProperWitness b q 33 k := by
    rcases cover_misses_33 hc h7 with ⟨_,w⟩ | w
    · exact (prime23_misses_33 hr w).elim
    · exact w
  obtain ⟨k,w⟩ := w33
  have hl : l = 1 ∨ l = 2 ∨ l = 3 := by have := w4.1; have := w4.2.1; omega
  have row : (q,b%q) ∈ residualRows4 := by
    rcases hl with rfl | rfl | rfl
    · exact residualRoots_4_1 hq hq5 hq7 w4 w
    · exact residualRoots_4_2 hq hq5 hq7 w4 w
    · exact residualRoots_4_3 hq hq5 hq7 w4 w
  have r23 : (23,b%23) ∈ ([(23,15),(23,20)] : List (Nat × Nat)) := by simpa using hr
  exact seven_classification_of_checked hc h7 (by decide) hq (by decide) hq7 hne
    residualExps_ge_two
    (List.all_eq_true.mp (List.all_eq_true.mp tables23 _ r23) _ row)

private theorem residual47 {b p l : Nat} (hc : Covers b [7,p,47]) (h7 : b%7 = 3 ∨ b%7 = 5)
    (hp : p.Prime) (hp5 : p ≠ 5) (hp7 : p ≠ 7) (hne : p ≠ 47)
    (hr : b%47 ∈ [6,8]) (w3 : ProperWitness b p 3 l) :
    ∃ m, (p,47,m,b%m) ∈ sevenFiniteRows ∨ (47,p,m,b%m) ∈ sevenFiniteRows := by
  have w33 : ∃ k, ProperWitness b p 33 k := by
    rcases cover_misses_33 hc h7 with w | ⟨_,w⟩
    · exact w
    · exact (prime47_misses_33 hr w).elim
  obtain ⟨k,w⟩ := w33
  have hl : l = 1 ∨ l = 2 := by have := w3.1; have := w3.2.1; omega
  have row : (p,b%p) ∈ residualRows3 := by
    rcases hl with rfl | rfl
    · exact residualRoots_3_1 hp hp5 hp7 w3 w
    · exact residualRoots_3_2 hp hp5 hp7 w3 w
  have r47 : (47,b%47) ∈ ([(47,6),(47,8)] : List (Nat × Nat)) := by simpa using hr
  rcases seven_classification_of_checked hc h7 hp (by decide) hp7 (by decide) hne
      residualExps_ge_two
      (List.all_eq_true.mp (List.all_eq_true.mp tables47 _ row) _ r47) with ⟨h,_⟩ | h
  · omega
  · exact h

private theorem complete_oriented {b p q k l : Nat} (hc : Covers b [7,p,q])
    (hb : b%7 = 3 ∨ b%7 = 5) (hp : p.Prime) (hq : q.Prime)
    (hp5 : p ≠ 5) (hq5 : q ≠ 5) (hp7 : p ≠ 7) (hq7 : q ≠ 7) (hne : p ≠ q)
    (w3 : ProperWitness b p 3 k) (w4 : ProperWitness b q 4 l) :
    (q = 13 ∧ b%13 ∈ [2,6,7,11]) ∨
      ∃ m, (p,q,m,b%m) ∈ sevenFiniteRows ∨ (q,p,m,b%m) ∈ sevenFiniteRows := by
  rcases seven_classification_except_residual hc hb hp hq hp5 hq5 hp7 hq7 hne w3 w4 with
    v | row | ⟨rfl,hr⟩ | ⟨rfl,hr⟩
  · exact Or.inl v
  · exact Or.inr row
  · exact residual23 hc hb hq hq5 hq7 hne hr w4
  · exact Or.inr (residual47 hc hb hp hp5 hp7 hne hr w3)

/-- The complete branch containing 7 and avoiding 5, under the no-pair condition. -/
theorem genuine_seven_without_five_iff {b p q : Nat} (hb : 2 ≤ b)
    (hp : p.Prime) (hq : q.Prime) (hp5 : p ≠ 5) (hq5 : q ≠ 5)
    (hp7 : p ≠ 7) (hq7 : q ≠ 7) (hn : NoPairCover b) :
    Covers b [7,p,q] ↔ 5 ≤ b ∧ (b%7 = 3 ∨ b%7 = 5) ∧
      (((q = 13 ∧ b%13 ∈ [2,6,7,11] ∧ ∃ k, ProperWitness b p 3 k) ∨
        (p = 13 ∧ b%13 ∈ [2,6,7,11] ∧ ∃ k, ProperWitness b q 3 k)) ∨
      ∃ m, (p,q,m,b%m) ∈ sevenFiniteRows ∨ (q,p,m,b%m) ∈ sevenFiniteRows) := by
  have swap : Covers b [7,p,q] ↔ Covers b [7,q,p] := by
    constructor <;> apply covers_mono <;> simp
  constructor
  · intro hc
    have hb5 : 5 ≤ b := by by_contra! h; exact no_small_base hb h hc
    have h7 := genuine_seven_without_five_residue hp hq hp5 hq5 hp7 hq7 hn hc
    have hne : p ≠ q := by
      intro he
      subst q
      exact hn 7 p (by decide) hp (covers_mono (by simp) hc)
    refine ⟨hb5,h7,?_⟩
    rcases seven_anchors_separate hc h7 hp hq hp5 hq5 with ⟨k,_,w3,w4⟩ | ⟨k,_,w3,w4⟩
    · rcases complete_oriented hc h7 hp hq hp5 hq5 hp7 hq7 hne w3 w4 with ⟨he,hr⟩ | row
      · exact Or.inl (Or.inl ⟨he,hr,k,w3⟩)
      · exact Or.inr row
    · rcases complete_oriented (swap.mp hc) h7 hq hp hq5 hp5 hq7 hp7
        (Ne.symm hne) w3 w4 with ⟨he,hr⟩ | ⟨m,row⟩
      · exact Or.inl (Or.inr ⟨he,hr,k,w3⟩)
      · exact Or.inr ⟨m,row.elim Or.inr Or.inl⟩
  · rintro ⟨hb5,h7, cases⟩
    rcases cases with (⟨rfl,hr,w⟩ | ⟨rfl,hr,w⟩) | ⟨m,row | row⟩
    · exact swap.mpr ((covers_seven_thirteen_iff hb5 h7 hr).mpr w)
    · exact (covers_seven_thirteen_iff hb5 h7 hr).mpr w
    · exact covers_of_sevenFiniteRows row
    · exact swap.mpr (covers_of_sevenFiniteRows row)

#print axioms genuine_seven_without_five_iff

end ModularCovers
