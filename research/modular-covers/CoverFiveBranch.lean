import CoverFiveAuxiliary

namespace ModularCovers

private theorem exclude_pair57 {b p : Nat} (hb : 5 ≤ b)
    (h5 : b % 5 = 2 ∨ b % 5 = 3) (noPair : ¬ Covers b [5, 7]) :
    p = 7 → b % p ≠ 3 ∧ b % p ≠ 5 := by
  rintro rfl
  have hr5 : (b % 35) % 5 = b % 5 := Nat.mod_mod_of_dvd _ (by decide)
  have hr7 : (b % 35) % 7 = b % 7 := Nat.mod_mod_of_dvd _ (by decide)
  have table : ∀ r : Fin 35, (r.val % 5 = 2 ∨ r.val % 5 = 3) →
      (r.val % 7 = 3 ∨ r.val % 7 = 5) → r.val ∈ [3,12,17,33] := by decide +kernel
  have hn : ¬ (b % 7 = 3 ∨ b % 7 = 5) := by
    intro h7
    apply noPair
    exact (pair57 b (by omega)).mpr ⟨by omega,
      table ⟨b % 35, Nat.mod_lt _ (by decide)⟩
        (by rwa [hr5]) (by rwa [hr7])⟩
  exact ⟨fun h => hn (Or.inl h), fun h => hn (Or.inr h)⟩

theorem fiveAuxiliaryRows_of_cover {b q p : Nat}
    (hb : 5 ≤ b) (h5 : b % 5 = 2 ∨ b % 5 = 3)
    (noPair : ¬ Covers b [5, 7])
    (hp : p.Prime) (hp3 : p ≠ 3) (hp5 : p ≠ 5)
    (hq : q.Prime) (h7 : 7 < q) (atTwo : ProperWitness b q 2 1)
    (cover : Covers b [5, q, p]) : (p, b % p) ∈ fiveAuxiliaryRows :=
  fiveAuxiliaryRows_of_progression
    (candidate_of_cover_with_five cover hp hp3 hp5 hq h7 atTwo)
    (exclude_pair57 hb h5 noPair)
    (fun _ => auxiliary_witness_on_progression cover hq h7 atTwo)

private theorem five_other_phases {b j : Nat} (h5 : b % 5 = 2 ∨ b % 5 = 3)
    (hj : 2 ≤ j) (hphase : j % 4 ≠ 2) :
    ∃ k, 0 < k ∧ k < j ∧ (b^j+1)%5 = b^k%5 := by
  let a := b % 5
  let r := if j % 4 = 3 then 3 else 4 + j % 4
  have hr : r < 6 := by dsimp [r]; split <;> omega
  have hrj : r ≤ j := by dsimp [r]; split <;> omega
  have hnr : r ≠ 0 ∧ r ≠ 1 ∧ r ≠ 2 := by dsimp [r]; split <;> omega
  have table : ∀ (x : Fin 5) (s : Fin 6), (x.val = 2 ∨ x.val = 3) →
      (s.val ≠ 0 ∧ s.val ≠ 1 ∧ s.val ≠ 2) → check x.val [5] s.val = true := by decide +kernel
  have cycle : ∀ x : Fin 5, (x.val = 2 ∨ x.val = 3) → x.val^4 ≡ 1 [MOD 5] := by decide +kernel
  have ha : a < 5 := Nat.mod_lt _ (by decide)
  obtain ⟨p, hp, k, hk, hkr, hm⟩ := check_iff.mp (table ⟨a, ha⟩ ⟨r, hr⟩ h5 hnr)
  simp only [List.mem_singleton] at hp
  subst p
  have hc := cycle ⟨a, ha⟩ h5
  have hb : a ≡ b [MOD 5] := Nat.mod_modEq ..
  have lj : a^j ≡ a^(j%4) [MOD 5] := reduceFivePower hc (Nat.mod_add_div j 4).symm
  have lr : a^r ≡ a^(j%4) [MOD 5] := by
    by_cases hh : j % 4 = 3
    · simpa [r, hh] using (Nat.ModEq.refl (n := 5) (a^3))
    · apply reduceFivePower (t := 1) hc
      simp [r, hh, Nat.add_comm]
  exact ⟨k, hk, lt_of_lt_of_le hkr hrj,
    (((hb.pow j).symm.trans (lj.trans lr.symm)).add_right 1).trans (hm.trans (hb.pow k))⟩

private theorem base_difference_le {b j k : Nat} (hb : 5 ≤ b)
    (hk : 0 < k) (hkj : k < j) : b^2 + 1 - b ≤ b^j + 1 - b^k := by
  have bk : b ≤ b^k := by
    simpa using Nat.pow_le_pow_right (by omega : 0 < b) (show 1 ≤ k by omega)
  have bj : b^k * b ≤ b^j := by
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hb1 := Nat.mul_le_mul_left b (show 1 ≤ b by omega)
  have hk1 := Nat.mul_le_mul_left (b^k) (show 1 ≤ b by omega)
  have hm := Nat.mul_le_mul_right (b-1) bk
  rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib, Nat.mul_one, Nat.mul_one,
    ← pow_two] at hm
  rw [Nat.mul_one, ← pow_two] at hb1
  rw [Nat.mul_one] at hk1
  omega

theorem cover_of_fiveAuxiliaryRow {b q p : Nat}
    (hb : 5 ≤ b) (h5 : b % 5 = 2 ∨ b % 5 = 3)
    (atTwo : ProperWitness b q 2 1) (row : (p, b % p) ∈ fiveAuxiliaryRows) :
    Covers b [5, q, p] := by
  have root : b^2 + 1 ≡ b [MOD q] := by simpa using atTwo.2.2.1
  have hq : q < b^2+1-b := by simpa using atTwo.2.2.2.2
  have build {j d k : Nat} (hd : d ∈ [5, q, p]) (hw : ProperWitness b d j k) :
      ∃ u ∈ [5, q, p], ∃ i, ProperWitness b u j i := ⟨d, hd, k, hw⟩
  intro j hj
  change ∃ u ∈ [5, q, p], ∃ i, ProperWitness b u j i
  by_cases h4 : j % 4 = 2
  · by_cases h12 : j % 12 = 6
    · obtain ⟨k, hk⟩ := fiveAuxiliaryRows_supply_progression hb row h12
      exact build (by simp) hk
    · obtain ⟨hc, hcycle⟩ := qCycle root
      have hphase : j % 6 = 2 ∨ j % 6 = 4 := by omega
      have sub {k : Nat} (hk : 0 < k) (hkj : k < j) (hm : (b^j+1)%q = b^k%q) :
          ∃ u ∈ [5, q, p], ∃ i, ProperWitness b u j i :=
        build (d := q) (by simp) ⟨hk, hkj, hm, atTwo.2.2.2.1,
          hq.trans_le (base_difference_le hb hk hkj)⟩
      rcases hphase with hp | hp
      · exact sub (k := 1) (by decide) (by omega)
          (by simpa using ((reduceFivePower hc (by omega : j = 2 + 6*(j/6))).add_right 1).trans root)
      · exact sub (k := 5) (by decide) (by omega)
          (((reduceFivePower hc (by omega : j = 4 + 6*(j/6))).add_right 1).trans hcycle)
  · obtain ⟨k, hk, hkj, hm⟩ := five_other_phases h5 hj h4
    have hpow : b ≤ b^k := by
      simpa using Nat.pow_le_pow_right (by omega : 0 < b) (show 1 ≤ k by omega)
    have hbig : b^k * b ≤ b^j := by
      rw [← pow_succ]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    have hmul := Nat.mul_le_mul_left (b^k) hb
    exact build (d := 5) (by simp) ⟨hk, hkj, hm, by decide, by omega⟩

theorem covers_five_iff_auxiliary_row {b q p : Nat}
    (hb : 5 ≤ b) (h5 : b % 5 = 2 ∨ b % 5 = 3) (noPair : ¬ Covers b [5, 7])
    (hp : p.Prime) (hp3 : p ≠ 3) (hp5 : p ≠ 5)
    (hq : q.Prime) (h7 : 7 < q) (atTwo : ProperWitness b q 2 1) :
    Covers b [5, q, p] ↔ (p, b % p) ∈ fiveAuxiliaryRows :=
  ⟨fiveAuxiliaryRows_of_cover hb h5 noPair hp hp3 hp5 hq h7 atTwo,
    cover_of_fiveAuxiliaryRow hb h5 atTwo⟩

example : ¬ ProperWitness 9 7 6 7 := by unfold ProperWitness; decide

#print axioms fiveAuxiliaryRows_of_cover
#print axioms cover_of_fiveAuxiliaryRow
#print axioms covers_five_iff_auxiliary_row

end ModularCovers
