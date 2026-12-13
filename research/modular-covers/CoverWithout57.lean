import CoverFamilies

namespace ModularCovers

private theorem mod_base (b : Nat) (h : b % 5865 = 266) {p : Nat}
    (hp : p ∈ [3,17,23]) : 266 ≡ b [MOD p] := by
  have hd : p ∣ 5865 := by
    simp at hp
    rcases hp with rfl | rfl | rfl <;> decide
  have hm : b % 5865 ≡ b [MOD 5865] := Nat.mod_modEq ..
  rw [h] at hm
  exact hm.of_dvd hd

private theorem period266 (p : Nat) (hp : p ∈ [3,17,23]) (r : Nat) (hr : 0 < r) :
    ∀ t, (266 : Nat)^(r+176*t) ≡ 266^r [MOD p] := by
  have seed : (266 : Nat)^177 ≡ 266 [MOD p] := by
    simp at hp
    rcases hp with rfl | rfl | rfl <;> decide +kernel
  intro t
  induction t with
  | zero => simpa using Nat.ModEq.refl ((266 : Nat)^r)
  | succ t ih =>
    have h' := seed.mul_left ((266 : Nat)^(r+176*t-1))
    rw [← pow_add, ← pow_succ] at h'
    rw [show r+176*t-1+177 = r+176*(t+1) by omega,
        show r+176*t-1+1 = r+176*t by omega] at h'
    exact h'.trans ih

/-- An infinite family with a proper-divisor cover avoiding both 5 and 7. -/
theorem covers266 {b : Nat} (hb : b % 5865 = 266) : Covers b [3,17,23] := by
  have bound : 266 ≤ b := by have := Nat.mod_le b 5865; omega
  intro j hj
  let r := if j < 16 then j else 16 + (j-16)%176
  have hr : 2 ≤ r ∧ r < 192 ∧ r ≤ j := by
    dsimp [r]
    split
    · omega
    · have hm := Nat.mod_le (j-16) 176
      have ht := Nat.mod_lt (j-16) (by decide : 0 < 176)
      omega
  have he : ∃ t, j = r+176*t := by
    dsimp [r]
    split
    · exact ⟨0, by omega⟩
    · exact ⟨(j-16)/176, by
        have := Nat.mod_add_div (j-16) 176
        omega⟩
  have tab : ∀ r : Fin 192, 2 ≤ r.val → check 266 [3,17,23] r.val = true := by
    decide +kernel
  obtain ⟨p,hp,k,hk,hkr,hm⟩ := check_iff.mp (tab ⟨r,hr.2.1⟩ hr.1)
  change k < r at hkr
  have hp' : 1 < p ∧ p ≤ 23 := by simp at hp; omega
  refine ⟨p,hp,k,hk,by omega,?_,hp'.1,?_⟩
  · have hmod := mod_base b hb hp
    have hj' : (266 : Nat)^j ≡ 266^r [MOD p] := by
      obtain ⟨t,ht⟩ := he
      rw [ht]
      exact period266 p hp r (by omega) t
    exact (((hmod.pow j).symm.trans hj').add_right 1).trans (hm.trans (hmod.pow k))
  · have hbk : b ≤ b^k := by
      simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < b) (show 1 ≤ k by omega)
    have hpow : b^(k+1) ≤ b^j := Nat.pow_le_pow_right (by omega) (by omega)
    rw [pow_succ] at hpow
    have hmul := Nat.mul_le_mul_left (b^k) bound
    omega

theorem no_pair266 {b p q : Nat} (hb : b % 5865 = 266)
    (hp : p.Prime) (hq : q.Prime) : ¬ Covers b [p,q] := by
  intro h
  have bound : 2 ≤ b := by have := Nat.mod_le b 5865; omega
  have h5 : b % 5 = 1 := by
    have hm := Nat.mod_mod_of_dvd b (by decide : 5 ∣ 5865)
    rw [hb] at hm
    exact hm.symm
  rcases two_base bound hp hq h with h | h
  · simp [Base35] at h
    have hm := Nat.mod_mod_of_dvd b (by decide : 5 ∣ 15)
    rcases h with he | he <;> rw [he, h5] at hm <;> contradiction
  · simp [Base57] at h
    have hm := Nat.mod_mod_of_dvd b (by decide : 5 ∣ 35)
    rcases h with he | he | he | he <;> rw [he, h5] at hm <;> contradiction

#print axioms covers266
#print axioms no_pair266

end ModularCovers
