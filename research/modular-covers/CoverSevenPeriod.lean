import CoverFiveGenuine

namespace ModularCovers

/-- The chosen prime and subtracting exponent for one representative. -/
def sevenPhaseOK (a : Nat) (ps : List Nat) (j : Nat) (w : Nat × Nat) : Bool :=
  let (p,k) := w
  decide (p ∈ ps ∧ 1 < p ∧ 0 < k ∧ k < j ∧
    ((a%p)^j+1)%p = (a%p)^k%p ∧ (j = 2 → p < a^2+1-a))

private theorem last_difference_large {b p j k : Nat} (hb : 10 ≤ b) (hp : p ≤ 103)
    (hj : 3 ≤ j) (hkj : k < j) : p < b^j+1-b^k := by
  have hbig : 10^3 ≤ b^j :=
    (Nat.pow_le_pow_left hb 3).trans (Nat.pow_le_pow_right (by omega) hj)
  have hmul : b^k*b ≤ b^j := by
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hmul10 := Nat.mul_le_mul_left (b^k) hb
  omega

private theorem first_difference_mono {a b : Nat} (ha : 10 ≤ a) (hab : a ≤ b) :
    a^2+1-a ≤ b^2+1-b := by
  have h := Nat.mul_le_mul hab (show a-1 ≤ b-1 by omega)
  rw [Nat.mul_sub_one, Nat.mul_sub_one, ← pow_two, ← pow_two] at h
  have ha2 := Nat.mul_le_mul_left a (show 1 ≤ a by omega)
  have hb2 := Nat.mul_le_mul_left b (show 1 ≤ b by omega)
  rw [Nat.mul_one, ← pow_two] at ha2 hb2
  omega

theorem cover_of_seven_phase_table {b a T : Nat} {ps : List Nat}
    (ha : 10 ≤ a) (hab : a ≤ b) (hT : 0 < T)
    (residue : ∀ p ∈ ps, a ≡ b [MOD p])
    (small : ∀ p ∈ ps, p ≤ 103)
    (cycle : ∀ p ∈ ps, (a%p)^T ≡ 1 [MOD p])
    (entries : List (Nat × Nat)) (size : entries.length = T)
    (checked : entries.zipIdx.all (fun (w,i) => sevenPhaseOK a ps (2+i) w) = true) :
    Covers b ps := by
  intro j hj
  let i : Fin T := ⟨(j-2)%T, Nat.mod_lt _ hT⟩
  let r := 2+i.val
  let w := (getElem entries i.val (by rw [size]; exact i.isLt))
  have hi : i.val < entries.zipIdx.length := by simpa [size] using i.isLt
  have mem : (w, i.val) ∈ entries.zipIdx := by
    have h := List.getElem_mem (l := entries.zipIdx) hi
    simpa [List.getElem_zipIdx, w] using h
  have ok : sevenPhaseOK a ps r w = true := List.all_eq_true.mp checked _ mem
  rcases ew : w with ⟨p,k⟩
  rw [ew] at ok
  have hw : p ∈ ps ∧ 1 < p ∧ 0 < k ∧ k < r ∧
      ((a%p)^r+1)%p = (a%p)^k%p ∧ (r = 2 → p < a^2+1-a) := by
    simpa only [sevenPhaseOK, decide_eq_true_eq] using ok
  have hrj : r ≤ j := by dsimp [r,i]; have := Nat.mod_le (j-2) T; omega
  have e : j = r+T*((j-2)/T) := by
    dsimp [r,i]
    have := Nat.mod_add_div (j-2) T
    omega
  have hm : a%p ≡ b [MOD p] := (Nat.mod_modEq a p).trans (residue p hw.1)
  have hper := reduceFivePower (cycle p hw.1) e
  refine ⟨p, hw.1, k, hw.2.2.1, lt_of_lt_of_le hw.2.2.2.1 hrj,
    (((hm.pow j).symm.trans hper).add_right 1).trans (hw.2.2.2.2.1.trans (hm.pow k)),
    hw.2.1, ?_⟩
  by_cases h : j = 2
  · have hk : k = 1 := by have := hw.2.2.1; have := hw.2.2.2.1; omega
    simpa [h,hk] using (hw.2.2.2.2.2 (by omega)).trans_le (first_difference_mono ha hab)
  · exact last_difference_large (ha.trans hab) (small p hw.1) (by omega)
      (lt_of_lt_of_le hw.2.2.2.1 hrj)

#print axioms cover_of_seven_phase_table

end ModularCovers
