import CoverSevenComplete
import CoverWithout57Complete

namespace ModularCovers

def fiveCertificate (b p q : Nat) : Prop :=
  5 ≤ b ∧ (b%5 = 2 ∨ b%5 = 3) ∧
    ((7 < p ∧ ProperWitness b p 2 1 ∧ (q,b%q) ∈ fiveAuxiliaryRows) ∨
     (7 < q ∧ ProperWitness b q 2 1 ∧ (p,b%p) ∈ fiveAuxiliaryRows))

def sevenCertificate (b p q : Nat) : Prop :=
  5 ≤ b ∧ (b%7 = 3 ∨ b%7 = 5) ∧
    (((q = 13 ∧ b%13 ∈ [2,6,7,11] ∧ ∃ k, ProperWitness b p 3 k) ∨
      (p = 13 ∧ b%13 ∈ [2,6,7,11] ∧ ∃ k, ProperWitness b q 3 k)) ∨
     ∃ m, (p,q,m,b%m) ∈ sevenFiniteRows ∨ (q,p,m,b%m) ∈ sevenFiniteRows)

def genuineTripleCertificate (b p q r : Nat) : Prop :=
  if p = 5 then fiveCertificate b q r
  else if q = 5 then fiveCertificate b p r
  else if r = 5 then fiveCertificate b p q
  else if p = 7 then sevenCertificate b q r
  else if q = 7 then sevenCertificate b p r
  else if r = 7 then sevenCertificate b p q
  else p = 3 ∧ ∃ m, (q,r,m,b%m) ∈ without57Rows

private theorem swapFront {b p q r : Nat} : Covers b [p,q,r] ↔ Covers b [q,p,r] := by
  constructor <;> apply covers_mono <;> simp

private theorem rotateFront {b p q r : Nat} : Covers b [p,q,r] ↔ Covers b [r,p,q] := by
  constructor <;> apply covers_mono <;> simp <;> tauto

/-- Complete classification of genuine three-prime covers, for distinct primes
in increasing order. The three finite lists are part of the certificate. -/
theorem genuine_triple_classification {b p q r : Nat}
    (hb : 2 ≤ b) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (hn : NoPairCover b) :
    Covers b [p,q,r] ↔ genuineTripleCertificate b p q r := by
  by_cases hp5 : p = 5
  · subst p
    simpa only [genuineTripleCertificate, if_pos rfl] using
      (covers_five_of_no_pair_iff hb hq hr (by omega) (by omega) hn :
        Covers b [5,q,r] ↔ fiveCertificate b q r)
  by_cases hq5 : q = 5
  · subst q
    rw [genuineTripleCertificate, if_neg hp5, if_pos rfl, swapFront]
    exact covers_five_of_no_pair_iff hb hp hr hp5 (by omega) hn
  by_cases hr5 : r = 5
  · subst r
    rw [genuineTripleCertificate, if_neg hp5, if_neg hq5, if_pos rfl, rotateFront]
    exact covers_five_of_no_pair_iff hb hp hq hp5 hq5 hn
  by_cases hp7 : p = 7
  · subst p
    rw [genuineTripleCertificate, if_neg hp5, if_neg hq5, if_neg hr5, if_pos rfl]
    exact genuine_seven_without_five_iff hb hq hr hq5 hr5 (by omega) (by omega) hn
  by_cases hq7 : q = 7
  · subst q
    rw [genuineTripleCertificate, if_neg hp5, if_neg hq5, if_neg hr5,
      if_neg hp7, if_pos rfl, swapFront]
    exact genuine_seven_without_five_iff hb hp hr hp5 hr5 hp7 (by omega) hn
  by_cases hr7 : r = 7
  · subst r
    rw [genuineTripleCertificate, if_neg hp5, if_neg hq5, if_neg hr5,
      if_neg hp7, if_neg hq7, if_pos rfl, rotateFront]
    exact genuine_seven_without_five_iff hb hp hq hp5 hq5 hp7 hq7 hn
  rw [genuineTripleCertificate, if_neg hp5, if_neg hq5, if_neg hr5,
    if_neg hp7, if_neg hq7, if_neg hr7]
  exact covers_without57_iff hp hq hr hpq hqr hp5 hq5 hr5 hp7 hq7 hr7

#print axioms genuine_triple_classification

end ModularCovers
