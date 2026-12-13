import CoverJointWitness

namespace ModularCovers

theorem reduceFivePower {b p T j r t : Nat} (h : b^T ≡ 1 [MOD p])
    (e : j = r + T*t) : b^j ≡ b^r [MOD p] := by
  rw [e, pow_add, pow_mul]
  simpa using (h.pow t).mul_left (b^r)

private theorem five_misses_progression {b j k : Nat} (hj : j % 12 = 6) :
    ¬ ProperWitness b 5 j k := by
  intro hw
  let a := b % 5
  have ha : a < 5 := Nat.mod_lt _ (by decide)
  have hm : a ≡ b [MOD 5] := Nat.mod_modEq ..
  have he : (a^j + 1) % 5 = a^k % 5 :=
    ((hm.pow j).add_right 1).trans (hw.2.2.1.trans (hm.pow k).symm)
  by_cases hz : a = 0
  · simp [hz, zero_pow (show j ≠ 0 by omega), zero_pow (Nat.ne_of_gt hw.1)] at he
  have cycles : ∀ x : Fin 5, x.val ≠ 0 → x.val^4 ≡ 1 [MOD 5] := by decide +kernel
  have misses : ∀ (x : Fin 5) (r : Fin 4), x.val ≠ 0 →
      (x.val^2 + 1) % 5 ≠ x.val^r.val % 5 := by decide +kernel
  have hc := cycles ⟨a, ha⟩ hz
  have lj : a^j ≡ a^2 [MOD 5] :=
    reduceFivePower hc (by have := Nat.mod_add_div j 4; omega : j = 2 + 4*(j/4))
  have lk : a^k ≡ a^(k%4) [MOD 5] := reduceFivePower hc (Nat.mod_add_div k 4).symm
  exact misses ⟨a, ha⟩ ⟨k%4, Nat.mod_lt _ (by decide)⟩ hz
    ((lj.add_right 1).symm.trans (he.trans lk))

private theorem root_misses_progression {b q j k : Nat}
    (hq : q.Prime) (h7 : 7 < q) (root : b^2 + 1 ≡ b [MOD q]) (hj : j % 12 = 6) :
    ¬ ProperWitness b q j k := by
  intro hw
  have h6 := (qCycle root).1
  have hj1 : b^j ≡ 1 [MOD q] := by
    rw [show j = 6 * (j / 6) by omega, pow_mul]
    simpa using h6.pow (j / 6)
  have hk2 : b^k ≡ 2 [MOD q] :=
    hw.2.2.1.symm.trans (by simpa using hj1.add_right 1)
  have hk6 : (b^k)^6 ≡ 1 [MOD q] := by
    rw [← pow_mul, Nat.mul_comm k 6, pow_mul]
    simpa using h6.pow k
  have h64 : 1 ≡ 64 [MOD q] := hk6.symm.trans (by simpa using hk2.pow 6)
  have hd : q ∣ 63 := (Nat.modEq_iff_dvd' (by decide : 1 ≤ 64)).mp h64
  rcases hq.dvd_mul.mp (show q ∣ 3^2 * 7 from hd) with h3 | h7'
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 3)).mp
      (hq.dvd_of_dvd_pow h3)
    omega
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 7)).mp h7'
    omega

theorem auxiliary_witness_on_progression {b q p j : Nat}
    (cover : Covers b [5, q, p]) (hq : q.Prime) (h7 : 7 < q)
    (atTwo : ProperWitness b q 2 1) (hj : j % 12 = 6) :
    ∃ k, ProperWitness b p j k := by
  have root : b^2 + 1 ≡ b [MOD q] := by simpa using atTwo.2.2.1
  obtain ⟨r, hr, k, hk⟩ := cover j (by omega)
  change ProperWitness b r j k at hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact (five_misses_progression hj hk).elim
  · exact (root_misses_progression hq h7 root hj hk).elim
  · exact ⟨k, hk⟩

/-- A checked period starts with the least positive progression representative.
Keeping the exhibited witness exponent preserves eligibility on every repeat. -/
theorem progression_witness_of_period {b p a T j : Nat}
    (ha : b % p = a) (hT : 0 < T) (h12 : 12 ∣ T)
    (cycle : a^T ≡ 1 [MOD p])
    (checked : ∀ r : Fin T, r.val % 12 = 6 → check a [p] r.val = true)
    (hj : j % 12 = 6) :
    ∃ k, 0 < k ∧ k < j ∧ (b^j+1)%p = b^k%p := by
  let r := j % T
  have hr : r < T := Nat.mod_lt _ hT
  have rel : r % 12 = 6 := by simpa [r, Nat.mod_mod_of_dvd _ h12] using hj
  obtain ⟨d, hd, k, hk, hkr, hm⟩ := check_iff.mp (checked ⟨r, hr⟩ rel)
  simp only [List.mem_singleton] at hd
  subst d
  have hb : a ≡ b [MOD p] := ha ▸ Nat.mod_modEq b p
  have lj : a^j ≡ a^r [MOD p] :=
    reduceFivePower cycle (Nat.mod_add_div j T).symm
  exact ⟨k, hk, lt_of_lt_of_le hkr (Nat.mod_le _ _),
    (((hb.pow j).symm.trans lj).add_right 1).trans (hm.trans (hb.pow k))⟩

theorem check_residue_of_properWitness {b p j k : Nat} (hw : ProperWitness b p j k) :
    check (b % p) [p] j = true := by
  have hm : b % p ≡ b [MOD p] := Nat.mod_modEq ..
  exact check_iff.mpr ⟨p, by simp, k, hw.1, hw.2.1,
    ((hm.pow j).add_right 1).trans (hw.2.2.1.trans (hm.pow k).symm)⟩

theorem properWitness_of_progression_hit {b p j k : Nat}
    (hb : 5 ≤ b) (hp : 1 < p) (hsmall : p ≤ 73)
    (hj : j % 12 = 6) (hk : 0 < k) (hkj : k < j)
    (hm : (b^j+1)%p = b^k%p) : ProperWitness b p j k := by
  have hbig : 5^6 ≤ b^j :=
    (Nat.pow_le_pow_left hb 6).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hmul : b^k * b ≤ b^j := by
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hmul5 := Nat.mul_le_mul_left (b^k) hb
  exact ⟨hk, hkj, hm, hp, by omega⟩

#print axioms auxiliary_witness_on_progression
#print axioms progression_witness_of_period

end ModularCovers
