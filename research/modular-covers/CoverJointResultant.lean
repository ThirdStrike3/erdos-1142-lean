import CoverJointWitness
import Mathlib.RingTheory.Polynomial.Resultant.Basic

namespace ModularCovers

open Polynomial

/-- The polynomial whose integer value is the difference used by a witness. -/
noncomputable def witnessPolynomial (j k : Nat) : ℤ[X] := X ^ j - X ^ k + 1

theorem dvd_resultant_of_common_value_dvd (f g : ℤ[X]) (b p : ℤ) {m n : Nat}
    (hm : f.natDegree ≤ m) (hn : g.natDegree ≤ n) (hpos : m ≠ 0 ∨ n ≠ 0)
    (hf : p ∣ f.eval b) (hg : p ∣ g.eval b) :
    p ∣ f.resultant g m n := by
  obtain ⟨u, v, _, _, huv⟩ := exists_mul_add_mul_eq_C_resultant f g hm hn hpos
  have he := congrArg (eval b) huv
  simp only [eval_add, eval_mul, eval_C] at he
  rw [← he]
  apply Int.dvd_add
  · rw [mul_comm]
    exact Int.dvd_mul_of_dvd_right hf
  · rw [mul_comm]
    exact Int.dvd_mul_of_dvd_right hg

private theorem witnessPolynomial_natDegree {j k : Nat} (hk : k < j) :
    (witnessPolynomial j k).natDegree = j := by
  unfold witnessPolynomial
  apply le_antisymm
  · apply natDegree_add_le_of_degree_le
    · refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · rw [natDegree_X_pow]
      · simpa only [natDegree_X_pow] using hk.le
    · simp
  · apply le_natDegree_of_ne_zero
    simp [coeff_add, coeff_sub, coeff_X_pow, coeff_one, ne_of_gt hk,
      ne_of_gt (Nat.zero_lt_of_lt hk)]

theorem dvd_witness_resultant (b p : ℤ) {j k h l : Nat} (hk : k < j) (hl : l < h)
    (hf : p ∣ difference b j k) (hg : p ∣ difference b h l) :
    p ∣ (witnessPolynomial j k).resultant (witnessPolynomial h l) := by
  rw [show (witnessPolynomial j k).resultant (witnessPolynomial h l) =
      (witnessPolynomial j k).resultant (witnessPolynomial h l) j h by
    rw [witnessPolynomial_natDegree hk, witnessPolynomial_natDegree hl]]
  apply dvd_resultant_of_common_value_dvd _ _ b p
    (witnessPolynomial_natDegree hk).le (witnessPolynomial_natDegree hl).le
    (Or.inl (ne_of_gt (Nat.zero_lt_of_lt hk)))
  · simpa [witnessPolynomial, difference] using hf
  · simpa [witnessPolynomial, difference] using hg

theorem dvd_resultant_of_two_properWitnesses {b p j k h l : Nat}
    (hf : ProperWitness b p j k) (hg : ProperWitness b p h l) :
    (p : ℤ) ∣ (witnessPolynomial j k).resultant (witnessPolynomial h l) :=
  dvd_witness_resultant b p hf.2.1 hg.2.1
    (dvd_difference_of_properWitness hf) (dvd_difference_of_properWitness hg)

#print axioms dvd_resultant_of_common_value_dvd
#print axioms dvd_witness_resultant
#print axioms dvd_resultant_of_two_properWitnesses

end ModularCovers
