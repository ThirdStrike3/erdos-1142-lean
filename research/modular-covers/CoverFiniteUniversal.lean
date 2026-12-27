import CoverJointResultant
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Data.ZMod.Basic

namespace ModularCovers

open Polynomial
noncomputable section
namespace FiniteUniversal

private theorem monic {j k : ℕ} (hk : k < j) : (witnessPolynomial j k).Monic := by
  have d : (X^k : ℤ[X]).degree < (X^j : ℤ[X]).degree := by
    simpa only [degree_X_pow, Nat.cast_lt] using hk
  apply ((monic_X_pow j).sub_of_left d).add_of_left
  rw [degree_sub_eq_left_of_degree_lt d, degree_one, degree_X_pow]
  exact_mod_cast (show 0 < j by omega)

private abbrev φ := Int.castRingHom (ZMod 2)
private abbrev F (j k : ℕ) := (witnessPolynomial j k).map φ
private abbrev x (j k : ℕ) := AdjoinRoot.mk (F j k) X

private theorem unit_x {j k : ℕ} (hk : 0 < k) (hkj : k < j) :
    IsUnit (x j k) := by
  have h := AdjoinRoot.mk_eq_zero.mpr (dvd_refl (F j k))
  have e : x j k ^ j - x j k ^ k + 1 = 0 := by
    unfold x
    simpa only [show F j k = X^j - X^k + 1 by simp [F, witnessPolynomial],
      map_add, map_sub, map_pow, map_one] using h
  apply IsUnit.of_mul_eq_one (x j k ^ (k-1) - x j k ^ (j-1))
  rw [mul_sub, ← pow_succ', ← pow_succ', Nat.sub_add_cancel hk,
    Nat.sub_add_cancel (show 1 ≤ j by omega)]
  exact sub_eq_iff_eq_add.mpr (by linear_combination -e)

def period (j k : ℕ) : ℕ := orderOf (x j k)

private theorem period_pos {j k : ℕ} (hk : 0 < k) (hkj : k < j) :
    0 < period j k := by
  letI := ((monic hkj).map φ).finite_adjoinRoot
  letI : Finite (AdjoinRoot (F j k)) := Module.finite_of_finite (ZMod 2)
  obtain ⟨u, hu⟩ := unit_x hk hkj
  unfold period
  rw [← hu]
  change 0 < orderOf (Units.coeHom (AdjoinRoot (F j k)) u)
  rw [orderOf_injective (Units.coeHom _) Units.val_injective]
  exact (isOfFinOrder_of_finite u).orderOf_pos

private theorem coprime_of_unit {f g : (ZMod 2)[X]} (h : IsUnit (AdjoinRoot.mk f g)) :
    IsCoprime f g := by
  obtain ⟨v, hv⟩ := h.exists_left_inv
  obtain ⟨a, rfl⟩ := AdjoinRoot.mk_surjective v
  have d : f ∣ 1 - a * g := AdjoinRoot.mk_eq_zero.mp (by simp [hv])
  obtain ⟨u, hu⟩ := d
  exact ⟨u, a, by rw [mul_comm u, ← hu, sub_add_cancel]⟩

theorem nonzero {j k h l : ℕ} (hk : 0 < k) (hkj : k < j) (hl : l < h)
    (hd : period j k ∣ h) :
    (witnessPolynomial j k).resultant (witnessPolynomial h l) ≠ 0 := by
  have xe : x j k ^ h = 1 := orderOf_dvd_iff_pow_eq_one.mp hd
  have e : AdjoinRoot.mk (F j k) (F h l) = -(x j k ^ l) := by
    rw [show F h l = X^h - X^l + 1 by simp [F, witnessPolynomial],
      map_add, map_sub, map_pow, map_pow, map_one]
    change x j k ^ h - x j k ^ l + 1 = _
    rw [xe, sub_eq_add_neg, add_right_comm, ← map_one (AdjoinRoot.mk (F j k)),
      ← map_add, show (1 + 1 : (ZMod 2)[X]) = 0 by
        simpa using congrArg (C : ZMod 2 →+* (ZMod 2)[X]) (by decide : (1+1 : ZMod 2) = 0),
      map_zero, zero_add]
  have cop : IsCoprime (F j k) (F h l) := coprime_of_unit (by
    rw [e]; exact ((unit_x hk hkj).pow l).neg)
  have nz := ((isUnit_resultant_iff_isCoprime ((monic hkj).map φ)).mpr cop).ne_zero
  unfold F at nz
  rw [(monic hkj).natDegree_map, (monic hl).natDegree_map, resultant_map_map] at nz
  intro hz
  exact nz (by rw [hz, map_zero])

/-- Multiplying by a common period makes every earlier root evaluate
the new leading power to one. -/
def nextExponent (s : Finset ℕ) :=
  (s.sup id + 1) * ∏ j ∈ s, ∏ k ∈ Finset.Ico 1 j, period j k

private theorem next_gt {s : Finset ℕ} {a : ℕ} (ha : a ∈ s) :
    a < nextExponent s := by
  have h : a ≤ s.sup id := Finset.le_sup (f := id) ha
  have pos : 0 < ∏ j ∈ s, ∏ k ∈ Finset.Ico 1 j, period j k := by
    refine Finset.prod_pos fun j _ => Finset.prod_pos fun k hk => ?_
    exact period_pos (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hk).2
  exact (Nat.succ_le_succ h).trans (Nat.le_mul_of_pos_right _ pos)

private theorem divides_next {s : Finset ℕ} {j k : ℕ} (hj : j ∈ s)
    (hk : 0 < k) (hkj : k < j) : period j k ∣ nextExponent s := by
  apply dvd_mul_of_dvd_right
  exact dvd_trans (Finset.dvd_prod_of_mem (period j) (Finset.mem_Ico.mpr ⟨hk,hkj⟩))
    (Finset.dvd_prod_of_mem (fun i => ∏ a ∈ Finset.Ico 1 i, period i a) hj)

/-- The first m+1 exponents, beginning at 2. -/
def exponents : ℕ → Finset ℕ
  | 0 => {2}
  | m+1 => insert (nextExponent (exponents m)) (exponents m)

private theorem initial (m : ℕ) : 2 ∈ exponents m := by
  induction m with
  | zero => simp [exponents]
  | succ m ih => exact Finset.mem_insert_of_mem ih

theorem card_exponents (m : ℕ) : (exponents m).card = m+1 := by
  induction m with
  | zero => simp [exponents]
  | succ m ih =>
    have fresh : nextExponent (exponents m) ∉ exponents m :=
      fun h => (lt_irrefl _ (next_gt h))
    rw [exponents, Finset.card_insert_of_notMem fresh, ih]

private theorem admissible {m j : ℕ} (hj : j ∈ exponents m) : 2 ≤ j := by
  induction m with
  | zero => simp [exponents] at hj; omega
  | succ m ih =>
    rw [exponents, Finset.mem_insert] at hj
    rcases hj with rfl | hj
    · exact (next_gt (initial m)).le
    · exact ih hj

private theorem separated {m j h k : ℕ} (hj : j ∈ exponents m)
    (hh : h ∈ exponents m) (lt : j < h) (hk : 0 < k) (hkj : k < j) :
    period j k ∣ h := by
  induction m with
  | zero => simp [exponents] at hj hh; omega
  | succ m ih =>
    rw [exponents, Finset.mem_insert] at hj hh
    rcases hj with rfl | hj
    · rcases hh with rfl | hh
      · exact (lt_irrefl _ lt).elim
      · exact (lt_asymm lt (next_gt hh)).elim
    rcases hh with rfl | hh
    · exact divides_next hj hk hkj
    · exact ih hj hh

def bound (m : ℕ) : ℕ :=
  max 1 ((exponents m).sup fun j => (exponents m).sup fun h =>
    (Finset.Ico 1 j).sup fun k => (Finset.Ico 1 h).sup fun l =>
      ((witnessPolynomial j k).resultant (witnessPolynomial h l)).natAbs)

private theorem common_bound {m j h b p : ℕ} (hj : j ∈ exponents m)
    (hh : h ∈ exponents m) (lt : j < h)
    (ej : ∃ k, ProperWitness b p j k) (eh : ∃ l, ProperWitness b p h l) :
    p ≤ bound m := by
  obtain ⟨k,wk⟩ := ej
  obtain ⟨l,wl⟩ := eh
  have nz := nonzero wk.1 wk.2.1 wl.2.1 (separated hj hh lt wk.1 wk.2.1)
  have dv := Int.natAbs_dvd_natAbs.mpr (dvd_resultant_of_two_properWitnesses wk wl)
  rw [Int.natAbs_natCast] at dv
  unfold bound
  refine (Nat.le_of_dvd (Int.natAbs_pos.mpr nz) dv).trans (le_max_of_le_right ?_)
  refine Finset.le_sup_of_le hj ?_
  refine Finset.le_sup_of_le hh ?_
  refine Finset.le_sup_of_le (Finset.mem_Ico.mpr ⟨wk.1,wk.2.1⟩) ?_
  exact Finset.le_sup_of_le (Finset.mem_Ico.mpr ⟨wl.1,wl.2.1⟩) le_rfl

theorem hits (m b : ℕ) (ps : List ℕ) (len : ps.length ≤ m) (hc : Covers b ps) :
    ∃ p ∈ ps, p ≤ bound m := by
  have witnesses : ∀ j ∈ exponents m, ∃ p ∈ ps, ∃ k, ProperWitness b p j k :=
    fun j hj => hc j (admissible hj)
  choose! f mem wf using witnesses
  have small : ps.toFinset.card < (exponents m).card := by
    rw [card_exponents]
    exact Nat.lt_succ_of_le (ps.toFinset_card_le.trans len)
  obtain ⟨j,hj,h,hh,ne,eq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to small
    (f := f) (fun i hi => List.mem_toFinset.mpr (mem i hi))
  refine ⟨f j, mem j hj, ?_⟩
  have wh := wf h hh
  rw [← eq] at wh
  rcases lt_or_gt_of_ne ne with lt | gt
  · exact common_bound hj hh lt (wf j hj) wh
  · exact common_bound hh hj gt wh (wf j hj)

end FiniteUniversal

/-- For every cover-size bound there is a uniform finite initial segment
meeting every cover, independently of the base. -/
theorem finite_universal (m : ℕ) :
    ∃ B : ℕ, ∀ (b : ℕ) (ps : List ℕ), ps.length ≤ m → Covers b ps → ∃ p ∈ ps, p ≤ B :=
  ⟨FiniteUniversal.bound m, FiniteUniversal.hits m⟩

#print axioms FiniteUniversal.nonzero
#print axioms FiniteUniversal.hits
#print axioms finite_universal

end
end ModularCovers
