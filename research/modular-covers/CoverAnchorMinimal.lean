import CoverThreeAnchors
import CoverWithout57

namespace ModularCovers

private theorem fixed_cover {b T start : Nat} {ps : List Nat}
    (hb : 7 ≤ b) (hstart : 2 ≤ start) (ht : 0 < T)
    (hp : ∀ p ∈ ps, 1 < p ∧ p ≤ 31)
    (seed : ∀ p ∈ ps, b^(T+1) ≡ b [MOD p])
    (screen : ∀ j : Fin (start+T), 2 ≤ j.val → check b ps j.val = true) :
    Covers b ps := by
  have period (p) (hm : p ∈ ps) (r : Nat) (hr : 0 < r) :
      ∀ t, b^(r+T*t) ≡ b^r [MOD p] := by
    intro t
    induction t with
    | zero => simpa using Nat.ModEq.refl (b^r)
    | succ t ih =>
      have h := (seed p hm).mul_left (b^(r+T*t-1))
      rw [← pow_add, ← pow_succ] at h
      rw [show r+T*t-1+(T+1) = r+T*(t+1) by rw [Nat.mul_succ]; omega,
          show r+T*t-1+1 = r+T*t by omega] at h
      exact h.trans ih
  intro j hj
  let r := if j < start then j else start + (j-start)%T
  have hh : 2 ≤ r ∧ r < start+T ∧ r ≤ j := by
    dsimp [r]
    split
    · omega
    · have := Nat.mod_le (j-start) T
      have := Nat.mod_lt (j-start) ht
      omega
  have he : ∃ t, j = r+T*t := by
    dsimp [r]
    split
    · exact ⟨0, by omega⟩
    · exact ⟨(j-start)/T, by have := Nat.mod_add_div (j-start) T; omega⟩
  obtain ⟨p,hm,k,hk,hr,hw⟩ := check_iff.mp (screen ⟨r,hh.2.1⟩ hh.1)
  change k < r at hr
  have bp : b ≤ b^k := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < b) (show 1 ≤ k by omega)
  have hpow : b^(k+1) ≤ b^j := Nat.pow_le_pow_right (by omega) (by omega)
  rw [pow_succ] at hpow
  have hmul := Nat.mul_le_mul_left (b^k) hb
  have hp' := hp p hm
  refine ⟨p,hm,k,hk,by omega,?_,hp'.1,by omega⟩
  obtain ⟨t,eq⟩ := he
  rw [eq]
  exact ((period p hm r (by omega) t).add_right 1).trans hw

theorem covers57 : Covers 57 [5,11,31] := by
  refine fixed_cover (T:=60) (start:=11) (by decide) (by decide) (by decide) ?_ ?_ ?_
  · intro p hp
    simp at hp
    rcases hp with rfl | rfl | rfl <;> decide
  · intro p hp
    simp at hp
    rcases hp with rfl | rfl | rfl <;> decide +kernel
  · decide +kernel

theorem covers89 : Covers 89 [7,13,19] := by
  refine fixed_cover (T:=36) (start:=19) (by decide) (by decide) (by decide) ?_ ?_ ?_
  · intro p hp
    simp at hp
    rcases hp with rfl | rfl | rfl <;> decide
  · intro p hp
    simp at hp
    rcases hp with rfl | rfl | rfl <;> decide +kernel
  · decide +kernel

theorem no_pair57 {p q} (hp : p.Prime) (hq : q.Prime) : ¬ Covers 57 [p,q] := by
  intro h
  have bad : ¬ TwoBase 57 := by unfold TwoBase Base35 Base57; decide +kernel
  exact bad (two_base (by decide) hp hq h)

theorem no_pair89 {p q} (hp : p.Prime) (hq : q.Prime) : ¬ Covers 89 [p,q] := by
  intro h
  have bad : ¬ TwoBase 89 := by unfold TwoBase Base35 Base57; decide +kernel
  exact bad (two_base (by decide) hp hq h)

/-- A set of at most two primes cannot meet these three genuine covers. -/
theorem no_two_anchors (p q : Nat) :
    ¬ ((p ∈ [3,17,23] ∨ q ∈ [3,17,23]) ∧
       (p ∈ [5,11,31] ∨ q ∈ [5,11,31]) ∧
       (p ∈ [7,13,19] ∨ q ∈ [7,13,19])) := by
  simp
  omega

#print axioms covers57
#print axioms covers89
#print axioms no_pair57
#print axioms no_pair89
#print axioms no_two_anchors

end ModularCovers
