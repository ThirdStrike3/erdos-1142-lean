import CoverFiveBranch

namespace ModularCovers

def NoPairCover (b : Nat) : Prop := ∀ p q, p.Prime → q.Prime → ¬ Covers b [p, q]

theorem positive_period {a p T : Nat} (cycle : a^(1+T) ≡ a [MOD p])
    {r t : Nat} (hr : 0 < r) : a^(r+T*t) ≡ a^r [MOD p] := by
  have step (s : Nat) (hs : 0 < s) : a^(s+T) ≡ a^s [MOD p] := by
    have h := cycle.mul_left (a^(s-1))
    rw [← pow_add, ← pow_succ] at h
    rwa [show s-1+(1+T) = s+T by omega, show s-1+1 = s by omega] at h
  induction t with
  | zero => simpa using (Nat.ModEq.refl (n := p) (a^r))
  | succ t ih =>
    rw [show r+T*(t+1) = r+T*t+T by rw [Nat.mul_add, Nat.mul_one]; omega]
    exact (step _ (by omega)).trans ih

theorem miss_of_positive_period {b p T j k : Nat} (hT : 0 < T)
    (cycle : (b%p)^(1+T) ≡ b%p [MOD p])
    (miss : ∀ r s, 1 ≤ r → r ≤ T → 1 ≤ s → s ≤ T →
      ((b%p)^r+1)%p ≠ (b%p)^s%p) : ¬ ProperWitness b p j k := by
  intro hw
  let r := 1+(j-1)%T
  let s := 1+(k-1)%T
  have hr : r ≤ T := by have := Nat.mod_lt (j-1) hT; dsimp [r]; omega
  have hs : s ≤ T := by have := Nat.mod_lt (k-1) hT; dsimp [s]; omega
  have he (n : Nat) (hn : 0 < n) : n = (1+(n-1)%T)+T*((n-1)/T) := by
    have := Nat.mod_add_div (n-1) T
    omega
  have hj := positive_period (t := (j-1)/T) cycle (show 0 < r by dsimp [r]; omega)
  have hk := positive_period (t := (k-1)/T) cycle (show 0 < s by dsimp [s]; omega)
  rw [← he j (by have := hw.1; have := hw.2.1; omega)] at hj
  rw [← he k hw.1] at hk
  have hm : b%p ≡ b [MOD p] := Nat.mod_modEq ..
  exact miss r s (by dsimp [r]; omega) hr (by dsimp [s]; omega) hs
    (((hj.symm.trans (hm.pow j)).add_right 1).trans
      (hw.2.2.1.trans ((hm.pow k).symm.trans hk)))

private theorem exceptional_five {b j k : Nat} (h : b%5 ≠ 2 ∧ b%5 ≠ 3) :
    ¬ ProperWitness b 5 j k := by
  have table : ∀ a : Fin 5, a.val ≠ 2 → a.val ≠ 3 →
      a.val^3 ≡ a.val [MOD 5] := by decide +kernel
  have miss : ∀ (a : Fin 5) (r s : Fin 3), a.val ≠ 2 → a.val ≠ 3 →
      1 ≤ r.val → 1 ≤ s.val →
      (a.val^r.val+1)%5 ≠ a.val^s.val%5 := by decide +kernel
  let a : Fin 5 := ⟨b%5, Nat.mod_lt _ (by decide)⟩
  exact miss_of_positive_period (T := 2) (by decide) (table a h.1 h.2)
    (fun r s rlo rhi slo shi =>
      miss a ⟨r, by omega⟩ ⟨s, by omega⟩ h.1 h.2 rlo slo)

private theorem exceptional_three {b j k : Nat} (h : b%3 ≠ 2) :
    ¬ ProperWitness b 3 j k := by
  have table : ∀ a : Fin 3, a.val ≠ 2 →
      a.val^2 ≡ a.val [MOD 3] ∧ (a.val+1)%3 ≠ a.val%3 := by decide +kernel
  obtain ⟨hc, hm⟩ := table ⟨b%3, Nat.mod_lt _ (by decide)⟩ h
  apply miss_of_positive_period (T := 1) (by decide) hc
  intro r s rlo rhi slo shi
  have : r = 1 := by omega
  have : s = 1 := by omega
  subst r; subst s
  simpa using hm

private theorem pair35_of_residues {b : Nat} (hb : 5 ≤ b)
    (h5 : b%5 = 2 ∨ b%5 = 3) (h3 : b%3 = 2) : Covers b [3,5] := by
  have table : ∀ a : Fin 15, (a.val%5 = 2 ∨ a.val%5 = 3) →
      a.val%3 = 2 → a.val ∈ [2,8] := by decide +kernel
  apply (pair35 b (by omega)).mpr
  exact ⟨by omega, table ⟨b%15, Nat.mod_lt _ (by decide)⟩
    (by simpa [Nat.mod_mod_of_dvd _ (by decide : 5 ∣ 15)] using h5)
    (by simpa [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 15)] using h3)⟩

private theorem pair57_of_residues {b : Nat} (hb : 5 ≤ b)
    (h5 : b%5 = 2 ∨ b%5 = 3) (h7 : b%7 = 3 ∨ b%7 = 5) : Covers b [5,7] := by
  have table : ∀ a : Fin 35, (a.val%5 = 2 ∨ a.val%5 = 3) →
      (a.val%7 = 3 ∨ a.val%7 = 5) → a.val ∈ [3,12,17,33] := by decide +kernel
  apply (pair57 b (by omega)).mpr
  exact ⟨by omega, table ⟨b%35, Nat.mod_lt _ (by decide)⟩
    (by simpa [Nat.mod_mod_of_dvd _ (by decide : 5 ∣ 35)] using h5)
    (by simpa [Nat.mod_mod_of_dvd _ (by decide : 7 ∣ 35)] using h7)⟩

private theorem witness_two_residue {b p : Nat} (hw : ProperWitness b p 2 1) :
    ((b%p)^2 + 1)%p = (b%p)%p := by
  have hm : b%p ≡ b [MOD p] := Nat.mod_modEq ..
  exact ((hm.pow 2).add_right 1).trans ((by simpa [pow_one] using hw.2.2.1 :
    b^2+1 ≡ b [MOD p]).trans hm.symm)

private theorem five_genuine_residue {b p q : Nat} (hp : p.Prime) (hq : q.Prime)
    (hn : NoPairCover b) (hc : Covers b [5,p,q]) : b%5 = 2 ∨ b%5 = 3 := by
  by_contra h
  push Not at h
  apply hn p q hp hq
  intro j hj
  obtain ⟨r, hr, k, hw⟩ := hc j hj
  change ProperWitness b r j k at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact (exceptional_five h hw).elim
  · exact ⟨_, by simp, k, hw⟩
  · exact ⟨_, by simp, k, hw⟩

private theorem prime_at_two_gt_seven {b q : Nat} (hb : 5 ≤ b)
    (hq : q.Prime) (hn : NoPairCover b) (h5 : b%5 = 2 ∨ b%5 = 3)
    (hw : ProperWitness b q 2 1) : 7 < q := by
  by_contra! h
  have choices : ∀ r : Fin 8, r.val.Prime → r.val = 2 ∨ r.val = 3 ∨ r.val = 5 ∨ r.val = 7 :=
    by decide +kernel
  rcases choices ⟨q, by omega⟩ hq with hq2 | hq3 | hq5 | hq7
  · change q = 2 at hq2
    subst q
    exact not_mod_two (by decide) hw.1 hw.2.2.1
  · change q = 3 at hq3
    subst q
    by_cases h3 : b%3 = 2
    · exact hn 3 5 (by decide) (by decide) (pair35_of_residues hb h5 h3)
    · exact exceptional_three h3 hw
  · change q = 5 at hq5
    subst q
    have table : ∀ a : Fin 5, (a.val^2 + 1)%5 ≠ a.val%5 := by decide +kernel
    exact table ⟨b%5, Nat.mod_lt _ (by decide)⟩ (witness_two_residue hw)
  · change q = 7 at hq7
    subst q
    have table : ∀ a : Fin 7, (a.val^2 + 1)%7 = a.val%7 →
        a.val = 3 ∨ a.val = 5 := by decide +kernel
    exact hn 5 7 (by decide) (by decide)
      (pair57_of_residues hb h5 (table ⟨b%7, Nat.mod_lt _ (by decide)⟩ (witness_two_residue hw)))

private theorem ordered_five {b q p : Nat} (hb : 5 ≤ b) (hp : p.Prime) (hq : q.Prime)
    (hp5 : p ≠ 5) (hn : NoPairCover b) (h5 : b%5 = 2 ∨ b%5 = 3)
    (hc : Covers b [5,q,p]) (hw : ProperWitness b q 2 1) :
    7 < q ∧ (p, b%p) ∈ fiveAuxiliaryRows := by
  have hq7 := prime_at_two_gt_seven hb hq hn h5 hw
  have hp3 : p ≠ 3 := by
    rintro rfl
    obtain ⟨k, hk⟩ := auxiliary_witness_on_progression hc hq hq7 hw (j := 6) (by decide)
    have h3 : b%3 = 2 := by
      by_contra h
      exact exceptional_three h hk
    exact hn 3 5 (by decide) (by decide) (pair35_of_residues hb h5 h3)
  exact ⟨hq7, fiveAuxiliaryRows_of_cover hb h5 (hn 5 7 (by decide) (by decide))
    hp hp3 hp5 hq hq7 hw hc⟩

theorem covers_five_of_no_pair_iff {b p q : Nat} (hb : 2 ≤ b)
    (hp : p.Prime) (hq : q.Prime) (hp5 : p ≠ 5) (hq5 : q ≠ 5) (hn : NoPairCover b) :
    Covers b [5,p,q] ↔ 5 ≤ b ∧ (b%5 = 2 ∨ b%5 = 3) ∧
      ((7 < p ∧ ProperWitness b p 2 1 ∧ (q, b%q) ∈ fiveAuxiliaryRows) ∨
       (7 < q ∧ ProperWitness b q 2 1 ∧ (p, b%p) ∈ fiveAuxiliaryRows)) := by
  have swap : Covers b [5,p,q] ↔ Covers b [5,q,p] := by
    constructor <;> apply covers_mono <;> simp
  constructor
  · intro hc
    have hb5 : 5 ≤ b := by by_contra! h; exact no_small_base hb h hc
    have h5 := five_genuine_residue hp hq hn hc
    refine ⟨hb5, h5, ?_⟩
    obtain ⟨r, hr, k, hw⟩ := hc 2 (by decide)
    change ProperWitness b r 2 k at hw
    have hk : k = 1 := by have := hw.1; have := hw.2.1; omega
    subst k
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · have table : ∀ a : Fin 5, (a.val^2 + 1)%5 ≠ a.val%5 := by decide +kernel
      exact (table ⟨b%5, Nat.mod_lt _ (by decide)⟩ (witness_two_residue hw)).elim
    · obtain ⟨h, row⟩ := ordered_five hb5 hq hp hq5 hn h5 hc hw
      exact Or.inl ⟨h, hw, row⟩
    · obtain ⟨h, row⟩ := ordered_five hb5 hp hq hp5 hn h5 (swap.mp hc) hw
      exact Or.inr ⟨h, hw, row⟩
  · rintro ⟨hb5, h5, case⟩
    rcases case with ⟨_, hw, row⟩ | ⟨_, hw, row⟩
    · exact cover_of_fiveAuxiliaryRow hb5 h5 hw row
    · exact swap.mpr (cover_of_fiveAuxiliaryRow hb5 h5 hw row)

#print axioms covers_five_of_no_pair_iff

end ModularCovers
