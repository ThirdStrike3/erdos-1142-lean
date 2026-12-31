import AnchorLift
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Algebra.Polynomial.Roots

namespace ModularCovers.Six.Sample
open Polynomial AnchorPattern
set_option maxHeartbeats 2000000

def base (n : Nat) := 16777216 + n
def value (b i k : Nat) := b^i + 1 - b^k
def small (b i k j t : Nat) : Bool :=
  decide ((value b i k).gcd (value b j t) + 1 < b)

noncomputable def tri (i k : Nat) : ℤ[X] := X^i - (X^k - 1)

theorem monic {i k : Nat} (h : k < i) : (tri i k).Monic := by
  apply monic_X_pow_sub
  apply lt_of_le_of_lt (degree_sub_le ..)
  simp [h]

theorem deg {i k : Nat} (h : k < i) : (tri i k).natDegree = i := by
  unfold tri
  rw [natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_pow]
  apply lt_of_le_of_lt (natDegree_sub_le ..)
  simp [h]

theorem val {i k b : Nat} (hb : 0 < b) (h : k < i) :
    (tri i k).eval (b : ℤ) = (value b i k : ℤ) := by
  have le := Nat.pow_le_pow_right hb h.le
  simp [tri,value,Nat.cast_sub (show b^k ≤ b^i+1 by omega)]
  ring

theorem fixed {i k j t : Nat} (hk : 0 < k) (hi : k < i) (ht : t < j)
    {u : ℤ[X]} (a : u ∣ tri i k) (c : u ∣ tri j t)
    {b : Nat} (hb : 0 < b) (ok : small b i k j t) :
    u.eval (b : ℤ) = u.eval 0 := by
  have dv (x : ℤ) {f : ℤ[X]} (d : u ∣ f) : u.eval x ∣ f.eval x := by
    obtain ⟨v,rfl⟩ := d
    rw [eval_mul]
    exact dvd_mul_right _ _
  have z := dv 0 a
  simp [tri,zero_pow hk.ne',zero_pow (by omega : i ≠ 0)] at z
  have z1 : (u.eval 0).natAbs ≤ 1 :=
    Nat.le_of_dvd (by decide) (Int.natAbs_dvd_natAbs.mpr (show u.eval 0 ∣ 1 from z))
  have d := dv b a
  have e := dv b c
  rw [val hb hi] at d
  rw [val hb ht] at e
  have m := Nat.dvd_gcd (Int.natAbs_dvd_natAbs.mpr d) (Int.natAbs_dvd_natAbs.mpr e)
  simp only [Int.natAbs_natCast] at m
  have pos : 0 < value b i k := by
    unfold value
    have := Nat.pow_le_pow_right hb hi.le
    omega
  have le := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ pos) m
  have hh := of_decide_eq_true ok
  have sub := Int.natAbs_dvd_natAbs.mpr (sub_dvd_eval_sub (b : ℤ) 0 u)
  rw [sub_zero, Int.natAbs_natCast] at sub
  by_contra ne
  have := Nat.le_of_dvd (Int.natAbs_pos.mpr (sub_ne_zero.mpr ne)) sub
  omega

theorem nonzero {i k j t : Nat} (hk : 0 < k) (hi : k < i) (ht : t < j)
    (lim : i ≤ 54) (ok : ∀ n < 55, small (base n) i k j t = true) :
    (tri i k).resultant (tri j t) ≠ 0 := by
  let φ := algebraMap ℤ ℚ
  have inj : Function.Injective φ := Int.cast_injective
  have hf := monic hi
  have hg := monic ht
  intro bad
  have bad' : ((tri i k).map φ).resultant ((tri j t).map φ) = 0 := by
    rw [natDegree_map_eq_of_injective inj, natDegree_map_eq_of_injective inj,
      resultant_map_map,bad,map_zero]
  apply (resultant_eq_zero_iff.mp bad').2
  apply isRelPrime_iff_isCoprime.mp
  intro w a c
  have wn := ne_zero_of_dvd_ne_zero (hf.map φ).ne_zero a
  obtain ⟨u,hu⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd ℚ hf a
  have um : u.Monic := by
    apply inj.monic_map_iff.mpr
    have lead := congrArg leadingCoeff hu
    rw [leadingCoeff_mul,leadingCoeff_C] at lead
    exact mul_right_cancel₀ (leadingCoeff_ne_zero.mpr wn) (lead.trans (one_mul _).symm)
  have ua : u ∣ tri i k := hf.dvd_of_fraction_map_dvd_fraction_map (K := ℚ) um
    (dvd_trans (dvd_of_mul_right_eq _ hu) a)
  have uc : u ∣ tri j t := hg.dvd_of_fraction_map_dvd_fraction_map (K := ℚ) um
    (dvd_trans (dvd_of_mul_right_eq _ hu) c)
  have eq : u = C (u.eval 0) := by
    apply eq_of_natDegree_lt_card_of_eval_eq _ _ (f := fun n : Fin 55 => (base n.val : ℤ))
    · intro n m h
      apply Fin.ext
      simpa [base] using h
    · intro n
      rw [eval_C]
      exact fixed hk hi ht ua uc (by unfold base; omega) (ok n.val n.isLt)
    · have le := natDegree_le_of_dvd ua hf.ne_zero
      rw [deg hi] at le
      simp only [natDegree_C,Fintype.card_fin]
      omega
  rw [← hu,eq,Polynomial.map_C,← C_mul]
  apply isUnit_C.mpr
  apply isUnit_iff_ne_zero.mpr
  intro zero
  apply wn
  rw [← hu,eq,Polynomial.map_C,← C_mul,zero,map_zero]

noncomputable def size (i k j t : Nat) := ((tri i k).resultant (tri j t)).natAbs

theorem dominates {b p i k j t : Nat} (hk : 0 < k) (hi : k < i) (ht : t < j)
    (lim : i ≤ 54) (ok : ∀ n < 55, small (base n) i k j t = true)
    (a : b^i+1 ≡ b^k [MOD p]) (c : b^j+1 ≡ b^t [MOD p]) : p ≤ size i k j t := by
  have dv {m l : Nat} (e : b^m+1 ≡ b^l [MOD p]) :
      (p : ℤ) ∣ (tri m l).eval (b : ℤ) := by
    simp only [tri,eval_sub,eval_pow,eval_X,eval_one]
    rw [show (b:ℤ)^m-((b:ℤ)^l-1) = (b:ℤ)^m+1-(b:ℤ)^l by ring]
    simpa using Nat.modEq_iff_dvd.mp e.symm
  obtain ⟨u,v,_,_,id⟩ := exists_mul_add_mul_eq_C_resultant (tri i k) (tri j t)
    le_rfl le_rfl (Or.inl (by rw [deg hi];omega))
  have h := congrArg (eval (b : ℤ)) id
  simp only [eval_add,eval_mul,eval_C] at h
  apply Nat.le_of_dvd (Int.natAbs_pos.mpr (nonzero hk hi ht lim ok))
  rw [← h]
  exact Int.natAbs_dvd_natAbs.mpr
    (Int.dvd_add (Int.dvd_mul_of_dvd_left (dv a)) (Int.dvd_mul_of_dvd_left (dv c)))

end ModularCovers.Six.Sample
