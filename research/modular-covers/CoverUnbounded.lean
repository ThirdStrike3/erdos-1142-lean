import CoverFamilies

namespace ModularCovers

private theorem reducePower {b p T j r t : Nat} (h : b^T ≡ 1 [MOD p])
    (e : j = r + T*t) : b^j ≡ b^r [MOD p] := by
  rw [e,pow_add,pow_mul]
  simpa using (h.pow t).mul_left (b^r)

private theorem qCycle {b q : Nat} (h : b^2 + 1 ≡ b [MOD q]) :
    b^6 ≡ 1 [MOD q] ∧ b^4 + 1 ≡ b^5 [MOD q] := by
  have h' := (h.mul_right b).add_right 1
  have three : b^3 + 1 ≡ 0 [MOD q] := by
    have lhs : (b^2 + 1)*b + 1 = (b^3+1) + b := by grind
    have rhs : b*b + 1 = b^2 + 1 := by grind
    rw [lhs,rhs] at h'
    apply Nat.ModEq.add_right_cancel' b
    simpa using h'.trans h
  have h1 : 2*(b^3+1) ≡ 0 [MOD q] := by simpa using three.mul_left 2
  have h2 := (three.pow 2).add_right 1
  have eq : (b^3+1)^2+1 = b^6 + 2*(b^3+1) := by grind
  rw [eq] at h2
  have six : b^6 ≡ 1 [MOD q] := by
    apply h1.add_right_cancel
    simpa using h2
  have hm := h.mul_right (b^4)
  have eq1 : (b^2+1)*b^4 = b^6+b^4 := by grind
  have eq2 : b*b^4 = b^5 := by grind
  rw [eq1, eq2] at hm
  exact ⟨six, (by simpa [Nat.add_comm] using (six.add_right (b^4)).symm.trans hm)⟩

private theorem p5Witness {b j : Nat} (h : b % 5 = 2) (hj : 2 ≤ j)
    (he : j % 4 ≠ 2) :
    ∃ k, 0 < k ∧ k < j ∧ (b^j+1) % 5 = b^k%5 := by
  let r := 4 + j%4
  have hr : r < 8 := by have := Nat.mod_lt j (by decide : 0 < 4); omega
  have ok : ∀ r : Fin 8, 4 ≤ r.val → r.val ≠ 6 →
      ∃ k : Fin 4, 0 < k.val ∧ k.val < (if r.val = 7 then 3 else r.val) ∧
        ((2:Nat)^r.val+1)%5 = 2^k.val%5 := by decide +kernel
  obtain ⟨k,hk,hkr,hm⟩ := ok ⟨r,hr⟩ (by dsimp [r]; omega) (by dsimp [r]; omega)
  have hk' : k.val < j := by
    change k.val < (if r = 7 then 3 else r) at hkr
    split at hkr <;> dsimp [r] at * <;> omega
  have hb : (2 : Nat) ≡ b [MOD 5] := by
    change 2 % 5 = b % 5
    rw [h]
  have cycle : (2:Nat)^4 ≡ 1 [MOD 5] := by decide +kernel
  have lj : (2:Nat)^j ≡ 2^(j%4) [MOD 5] :=
    reducePower cycle (Nat.mod_add_div j 4).symm
  have lr : (2:Nat)^r ≡ 2^(j%4) [MOD 5] :=
    reducePower cycle (by dsimp [r]; omega : r = j%4+4*1)
  exact ⟨k.val,hk,hk',
    (((hb.pow j).symm.trans (lj.trans lr.symm)).add_right 1).trans (hm.trans (hb.pow k.val))⟩

private theorem p11Witness {b j : Nat} (h : b%11 = 2) (hj : j%12 = 6) :
    ∃ k, 0 < k ∧ k < j ∧ (b^j+1)%11 = b^k%11 := by
  let r := j%60
  have hr : r < 60 := Nat.mod_lt _ (by decide)
  have rel : r%12 = 6 := by
    simpa [r,Nat.mod_mod_of_dvd _ (by decide : 12 ∣ 60)] using hj
  have ok : ∀ r : Fin 60, r.val%12 = 6 → check 2 [11] r.val = true := by decide +kernel
  obtain ⟨p,hp,k,hk,hkr,hm⟩ := check_iff.mp (ok ⟨r,hr⟩ rel)
  simp only [List.mem_singleton] at hp
  subst p
  have hb : (2 : Nat) ≡ b [MOD 11] := by change 2%11 = b%11; rw [h]
  have per : (2:Nat)^60 ≡ 1 [MOD 11] := by decide +kernel
  have lj : (2:Nat)^j ≡ 2^r [MOD 11] :=
    reducePower per (Nat.mod_add_div j 60).symm
  change k < r at hkr
  exact ⟨k,hk,lt_of_lt_of_le hkr (Nat.mod_le _ _),
    (((hb.pow j).symm.trans lj).add_right 1).trans (hm.trans (hb.pow k))⟩

/-- Conditional form of the construction. The CRT supplies the base congruences. -/
theorem covers_5_11_q {b q : Nat} (hq : 11 < q) (hb : q ≤ b)
    (h5 : b%5 = 2) (h11 : b%11 = 2) (root : b^2+1 ≡ b [MOD q]) :
    Covers b [5,11,q] := by
  have build (j p k : Nat) (hp : p ∈ [5,11,q]) (hk : 0 < k) (hkj : k < j)
      (hm : (b^j+1)%p = b^k%p) :
      ∃ p ∈ [5,11,q], ∃ k, 0 < k ∧ k < j ∧
        (b^j+1)%p = b^k%p ∧ 1 < p ∧ p < b^j+1-b^k := by
    have pp : 1 < p ∧ p ≤ b := by simp at hp; omega
    have bk : b ≤ b^k := by
      simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < b) (show 1 ≤ k by omega)
    have hh : b^(k+1) ≤ b^j := Nat.pow_le_pow_right (by omega) hkj
    rw [pow_succ] at hh
    have mul := Nat.mul_le_mul_left (b^k) (show 2 ≤ b by omega)
    exact ⟨p,hp,k,hk,hkj,hm,pp.1,by omega⟩
  intro j hj
  by_cases mod4 : j%4 = 2
  · by_cases mod12 : j%12 = 6
    · obtain ⟨k,hk,hkj,hm⟩ := p11Witness h11 mod12
      exact build j 11 k (by simp) hk hkj hm
    · obtain ⟨h6,h4⟩ := qCycle root
      have jj := Nat.mod_add_div j 6
      have jm : j%6 = 2 ∨ j%6 = 4 := by omega
      rcases jm with je | je
      · have he : j = 2 + 6*(j/6) := by omega
        have hj' := (reducePower h6 he).add_right 1
        exact build j q 1 (by simp) (by decide) (by omega) (by simpa using hj'.trans root)
      · have he : j = 4 + 6*(j/6) := by omega
        exact build j q 5 (by simp) (by decide) (by omega)
          (((reducePower h6 he).add_right 1).trans h4)
  · obtain ⟨k,hk,hkj,hm⟩ := p5Witness h5 hj mod4
    exact build j 5 k (by simp) hk hkj hm

/-- An exponent-two obstruction to every cover using primes below q. -/
theorem no_cover_below_q {b q : Nat} {ps : List Nat} (h5 : b%5 = 2) (h11 : b%11 = 2)
    (vanish : ∀ p, p.Prime → p < q → p ≠ 5 → p ≠ 11 → p ∣ b)
    (bound : ∀ p ∈ ps, p.Prime ∧ p < q) : ¬ Covers b ps := by
  intro cover
  obtain ⟨p,hp,k,hk,hkj,hm,_,_⟩ := cover 2 (by decide)
  have ek : k = 1 := by omega
  subst k
  have z : (b^2+1)%p = b%p := by simpa using hm
  have reduce (a : Nat) (ha : a ≡ b [MOD p]) : (a^2+1)%p = a%p :=
    ((ha.pow 2).add_right 1).trans (z.trans ha.symm)
  by_cases e5 : p = 5
  · subst p
    have ha : 2 ≡ b [MOD 5] := by change 2%5 = b%5; rw [h5]
    have hm := reduce 2 ha
    simp at hm
  by_cases e11 : p = 11
  · subst p
    have ha : 2 ≡ b [MOD 11] := by change 2%11 = b%11; rw [h11]
    have hm := reduce 2 ha
    simp at hm
  have f := bound p hp
  have ha : 0 ≡ b [MOD p] := (Nat.modEq_zero_iff_dvd.mpr (vanish p f.1 f.2 e5 e11)).symm
  have hd := reduce 0 ha
  have hp2 := f.1.two_le
  simp [Nat.mod_eq_of_lt (show 1 < p by omega)] at hd

theorem no_pair_for_unbounded_family {b q p r : Nat} (hb : 2 ≤ b) (hq : 11 < q)
    (hp : p.Prime) (hr : r.Prime)
    (vanish : ∀ p, p.Prime → p < q → p ≠ 5 → p ≠ 11 → p ∣ b) :
    ¬ Covers b [p,r] := by
  intro h
  have d3 := vanish 3 (by decide) (by omega) (by decide) (by decide)
  have d7 := vanish 7 (by decide) (by omega) (by decide) (by decide)
  have b3 : b%3 = 0 := Nat.mod_eq_zero_of_dvd d3
  have b7 : b%7 = 0 := Nat.mod_eq_zero_of_dvd d7
  rcases two_base hb hp hr h with h | h
  · simp [Base35] at h
    have e := Nat.mod_mod_of_dvd b (by decide : 3 ∣ 15)
    rcases h with he | he <;> rw [he,b3] at e <;> contradiction
  · simp [Base57] at h
    have e := Nat.mod_mod_of_dvd b (by decide : 7 ∣ 35)
    rcases h with he | he | he | he <;> rw [he,b7] at e <;> contradiction

#print axioms covers_5_11_q
#print axioms no_cover_below_q
#print axioms no_pair_for_unbounded_family

end ModularCovers
