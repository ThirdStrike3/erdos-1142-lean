import CoverFiveGenuine

namespace ModularCovers

private theorem seven_thirteen_hit {b j : Nat} (ha : b%7 = 3 ∨ b%7 = 5)
    (hb : b%13 ∈ [2,6,7,11]) (hj : 2 ≤ j) (h3 : j ≠ 3) :
    ∃ p ∈ [7,13], ∃ k, 0 < k ∧ k < j ∧ (b^j+1)%p = b^k%p := by
  let r := if j < 14 then j else 14+(j-14)%12
  have low : 2 ≤ r := by dsimp [r]; split <;> omega
  have bound : r < 26 := by dsimp [r]; split <;> omega
  have ne3 : r ≠ 3 := by dsimp [r]; split <;> omega
  have le : r ≤ j := by
    dsimp [r]; split
    · omega
    · have := Nat.mod_le (j-14) 12; omega
  have e : ∃ t, j = r + 12*t := by
    dsimp [r]; split
    · exact ⟨0, by omega⟩
    · exact ⟨(j-14)/12, by have := Nat.mod_add_div (j-14) 12; omega⟩
  obtain ⟨t,e⟩ := e
  have table : ∀ (u : Fin 7) (v : Fin 13) (i : Fin 26),
      (u.val = 3 ∨ u.val = 5) → v.val ∈ [2,6,7,11] →
      2 ≤ i.val → i.val ≠ 3 →
      check u.val [7] i.val = true ∨ check v.val [13] i.val = true := by decide +kernel
  have c7 : ∀ a : Fin 7, (a.val = 3 ∨ a.val = 5) → a.val^12 ≡ 1 [MOD 7] := by decide +kernel
  have c13 : ∀ a : Fin 13, a.val ∈ [2,6,7,11] → a.val^12 ≡ 1 [MOD 13] := by decide +kernel
  let u : Fin 7 := ⟨b%7, Nat.mod_lt _ (by decide)⟩
  let v : Fin 13 := ⟨b%13, Nat.mod_lt _ (by decide)⟩
  have lift {p : Nat} (period : (b%p)^12 ≡ 1 [MOD p])
      (hp : p ∈ [7,13]) (hit : check (b%p) [p] r = true) :
      ∃ p ∈ [7,13], ∃ k, 0 < k ∧ k < j ∧ (b^j+1)%p = b^k%p := by
    obtain ⟨d, hd, k, hk, hkr, hm⟩ := check_iff.mp hit
    simp only [List.mem_singleton] at hd
    subst d
    have hm' : b%p ≡ b [MOD p] := Nat.mod_modEq ..
    exact ⟨p,hp,k,hk,hkr.trans_le le,
      (((hm'.pow j).symm.trans (reduceFivePower period e)).add_right 1).trans
        (hm.trans (hm'.pow k))⟩
  rcases table u v ⟨r,bound⟩ ha hb low ne3 with h | h
  · exact lift (c7 u ha) (by simp) h
  · exact lift (c13 v hb) (by simp) h

theorem covers_seven_thirteen_iff {b q : Nat} (hb : 5 ≤ b)
    (ha : b%7 = 3 ∨ b%7 = 5) (h13 : b%13 ∈ [2,6,7,11]) :
    Covers b [7,13,q] ↔ ∃ k, ProperWitness b q 3 k := by
  constructor
  · intro h
    obtain ⟨p,hp,k,hw⟩ := h 3 (by decide)
    change ProperWitness b p 3 k at hw
    have miss7 : ∀ a : Fin 7, (a.val = 3 ∨ a.val = 5) →
        check a.val [7] 3 = false := by decide +kernel
    have miss13 : ∀ a : Fin 13, a.val ∈ [2,6,7,11] →
        check a.val [13] 3 = false := by decide +kernel
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · have hfalse := miss7 ⟨b%7, Nat.mod_lt _ (by decide)⟩ ha
      have htrue := check_residue_of_properWitness hw
      simp_all
    · have hfalse := miss13 ⟨b%13, Nat.mod_lt _ (by decide)⟩ h13
      have htrue := check_residue_of_properWitness hw
      simp_all
    · exact ⟨k,hw⟩
  · rintro ⟨k,hk⟩ j hj
    by_cases h3 : j = 3
    · exact ⟨q,by simp,k,h3 ▸ hk⟩
    obtain ⟨p,hp,i,hi,hij,hm⟩ := seven_thirteen_hit ha h13 hj h3
    have pp : 1 < p ∧ p ≤ 13 := by simp at hp; omega
    have bi : b ≤ b^i := by
      simpa using Nat.pow_le_pow_right (by omega : 0 < b) (show 1 ≤ i by omega)
    have bj : b^i*b ≤ b^j := by
      rw [← pow_succ]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    have bm := Nat.mul_le_mul_left (b^i) hb
    have mem : p ∈ [7,13,q] := by simp at hp ⊢; aesop
    exact ⟨p,mem,i,hi,hij,hm,pp.1,by omega⟩

#print axioms covers_seven_thirteen_iff

end ModularCovers
