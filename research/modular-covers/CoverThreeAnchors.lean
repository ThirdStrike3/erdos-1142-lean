import CoverShared45
import CoverSharedEarly
import CoverFamilies

namespace ModularCovers

private def AtExp (b p j : Nat) : Prop :=
  ∃ k, 0 < k ∧ k < j ∧ (p : Int) ∣ difference (b : Int) j k

private theorem cast_difference (b p j k : Nat) :
    (p : Int) ∣ difference (b : Int) j k ↔ (b^j+1)%p = b^k%p := by
  have h := Nat.modEq_iff_dvd (a := b^k) (b := b^j+1) (n := p)
  rw [← eq_comm]
  unfold difference
  convert h.symm using 1
  grind

private theorem getAt {b ps j} (h : Covers b ps) (hj : 2 ≤ j) :
    ∃ p ∈ ps, AtExp b p j := by
  obtain ⟨p,hp,k,hk,hkj,hm,_,_⟩ := h j hj
  exact ⟨p,hp,k,hk,hkj,(cast_difference b p j k).mpr hm⟩

private theorem checkAt {b p j} (h : AtExp b p j) : check (b%p) [p] j = true := by
  obtain ⟨k,hk,hkj,hd⟩ := h
  have hm : b % p ≡ b [MOD p] := Nat.mod_modEq ..
  exact check_iff.mpr ⟨p,by simp,k,hk,hkj,
    ((hm.pow j).add_right 1).trans (((cast_difference b p j k).mp hd).trans (hm.pow k).symm)⟩

private theorem dvd_one_false {p : Nat} (h : p.Prime) (hd : (p : Int) ∣ (1 : Int)) : False := by
  have d : p ∣ 1 := Int.natCast_dvd_natCast.mp (by simpa using hd)
  have := Nat.le_of_dvd (by decide : 0 < 1) d
  have := h.two_le
  omega

private theorem prime_eq {p n : Nat} (hp : p.Prime) (hn : n.Prime)
    (hd : (p : Int) ∣ (n : Int)) : p = n := by
  rcases (Nat.dvd_prime hn).mp (Int.natCast_dvd_natCast.mp hd) with hh | hh
  · have := hp.two_le
    omega
  · exact hh

/-- Every three-prime cover contains at least one of 3, 5 and 7. -/
theorem triple_meets_357 {b p q r : Nat} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (h : Covers b [p,q,r]) :
    p ∈ [3,5,7] ∨ q ∈ [3,5,7] ∨ r ∈ [3,5,7] := by
  by_cases h2 : p = 2
  · subst p
    have := pair_primes hq hr (drop_two h)
    simp
    omega
  by_contra hn
  have facts (a : Nat) (ha : a ∈ [p,q,r]) :
      a.Prime ∧ a ≠ 2 ∧ a ≠ 3 ∧ a ≠ 5 ∧ a ≠ 7 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at ha hn
    have hpl := hp.two_le
    rcases ha with rfl | rfl | rfl
    · exact ⟨hp, by omega, by omega, by omega, by omega⟩
    · exact ⟨hq, by omega, by omega, by omega, by omega⟩
    · exact ⟨hr, by omega, by omega, by omega, by omega⟩
  obtain ⟨a,ha,k,hk,hkj,hA⟩ := getAt h (j := 2) (by decide)
  obtain ⟨c,hc,i,hi,hij,hC⟩ := getAt h (j := 3) (by decide)
  obtain ⟨d,hd,l,hl,hlj,hD⟩ := getAt h (j := 4) (by decide)
  obtain ⟨e,he,s,hs,hsj,hE⟩ := getAt h (j := 5) (by decide)
  obtain ⟨f,hf,u,hu,huj,hF⟩ := getAt h (j := 6) (by decide)
  obtain ⟨g,hg,v,hv,hvj,hG⟩ := getAt h (j := 9) (by decide)
  have ac : a ≠ c := by
    intro eq
    subst c
    exact dvd_one_false (facts a ha).1 (shared23 b a hk hkj hi hij hA hC)
  have ad : a ≠ d := by
    intro eq
    subst d
    rcases shared24 b a hk hkj hl hlj hA hD with x | x
    · exact (facts a ha).2.1 (prime_eq (facts a ha).1 (by decide : Nat.Prime 2) x)
    · exact (facts a ha).2.2.1 (prime_eq (facts a ha).1 (by decide : Nat.Prime 3) x)
  have ae : a ≠ e := by
    intro eq
    subst e
    rcases shared25 b a hk hkj hs hsj hA hE with x | x
    · exact (facts a ha).2.1 (prime_eq (facts a ha).1 (by decide : Nat.Prime 2) x)
    · exact (facts a ha).2.2.2.2 (prime_eq (facts a ha).1 (by decide : Nat.Prime 7) x)
  have cd : c ≠ d := by
    intro eq
    subst d
    rcases shared34 b c hi hij hl hlj hC hD with x | x
    · exact dvd_one_false (facts c hc).1 x
    · exact (facts c hc).2.2.2.1 (prime_eq (facts c hc).1 (by decide : Nat.Prime 5) x)
  have ce : c ≠ e := by
    intro eq
    subst e
    rcases shared35 b c hi hij hs hsj hC hE with x | x | x
    · exact dvd_one_false (facts c hc).1 x
    · exact (facts c hc).2.1 (prime_eq (facts c hc).1 (by decide : Nat.Prime 2) x)
    · exact (facts c hc).2.2.2.1 (prime_eq (facts c hc).1 (by decide : Nat.Prime 5) x)
  have de : d = e := by
    have a' := ha
    have c' := hc
    have d' := hd
    have e' := he
    simp at a' c' d' e'
    omega
  subst e
  have d17 : d = 17 := by
    rcases shared45 b d hl hlj hs hsj hD hE with x | x | x | x
    · exact (dvd_one_false (facts d hd).1 x).elim
    · exact ((facts d hd).2.1 (prime_eq (facts d hd).1 (by decide : Nat.Prime 2) x)).elim
    · exact ((facts d hd).2.2.2.1 (prime_eq (facts d hd).1 (by decide : Nat.Prime 5) x)).elim
    · exact prime_eq (facts d hd).1 (by decide : Nat.Prime 17) x
  subst d
  have no17 : check (b%17) [17] 6 = false ∧ check (b%17) [17] 9 = false := by
    have ok : ∀ x : Fin 17, check x.val [17] 4 = true → check x.val [17] 5 = true →
        check x.val [17] 6 = false ∧ check x.val [17] 9 = false := by decide +kernel
    exact ok ⟨b%17,Nat.mod_lt _ (by decide)⟩
      (checkAt ⟨l,hl,hlj,hD⟩) (checkAt ⟨s,hs,hsj,hE⟩)
  have af : a ≠ f := by
    intro eq
    subst f
    rcases shared26 b a hk hkj hu huj hA hF with x | x
    · exact (facts a ha).2.2.1 (prime_eq (facts a ha).1 (by decide : Nat.Prime 3) x)
    · exact (facts a ha).2.2.2.2 (prime_eq (facts a ha).1 (by decide : Nat.Prime 7) x)
  have ag : a ≠ g := by
    intro eq
    subst g
    exact dvd_one_false (facts a ha).1 (shared29 b a hk hkj hv hvj hA hG)
  have f17 : f ≠ 17 := by
    intro eq
    subst f
    have z := checkAt ⟨u,hu,huj,hF⟩
    rw [no17.1] at z
    contradiction
  have g17 : g ≠ 17 := by
    intro eq
    subst g
    have z := checkAt ⟨v,hv,hvj,hG⟩
    rw [no17.2] at z
    contradiction
  have cf : c = f := by
    have a' := ha
    have c' := hc
    have d' := hd
    have f' := hf
    simp at a' c' d' f'
    omega
  have cg : c = g := by
    have a' := ha
    have c' := hc
    have d' := hd
    have g' := hg
    simp at a' c' d' g'
    omega
  subst f
  subst g
  have c19 : c = 19 := by
    rcases shared36 b c hi hij hu huj hC hF with x | x | x | x
    · exact ((facts c hc).2.1 (prime_eq (facts c hc).1 (by decide : Nat.Prime 2) x)).elim
    · exact ((facts c hc).2.2.2.2 (prime_eq (facts c hc).1 (by decide : Nat.Prime 7) x)).elim
    · exact (cd (prime_eq (facts c hc).1 (by decide : Nat.Prime 17) x)).elim
    · exact prime_eq (facts c hc).1 (by decide : Nat.Prime 19) x
  subst c
  have ok : ∀ x : Fin 19, check x.val [19] 3 = true → check x.val [19] 6 = true →
      check x.val [19] 9 = false := by decide +kernel
  have no9 := ok ⟨b%19,Nat.mod_lt _ (by decide)⟩
    (checkAt ⟨i,hi,hij,hC⟩) (checkAt ⟨u,hu,huj,hF⟩)
  have yes9 := checkAt ⟨v,hv,hvj,hG⟩
  rw [no9] at yes9
  contradiction

#print axioms triple_meets_357

end ModularCovers
