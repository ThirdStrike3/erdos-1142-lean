import CoverSharedEarly
import CoverFamilies

namespace ModularCovers

def EarlyPrime (p : Nat) : Prop := p ∈ [3,5,7,11,17,19,23]
private def early (b p j : Nat) : Prop :=
  ∃ k, 0 < k ∧ k < j ∧ (p : Int) ∣ difference (b : Int) j k

private theorem early_of_cover {b ps j} (h : Covers b ps) (hj : 2 ≤ j) :
    ∃ p ∈ ps, early b p j := by
  obtain ⟨p,hp,k,hk,hkj,hm,_,_⟩ := h j hj
  refine ⟨p,hp,k,hk,hkj,?_⟩
  have hm' : b^k ≡ b^j+1 [MOD p] := hm.symm
  have hd := hm'.dvd
  unfold difference
  convert hd using 1
  grind

private theorem factor_small {p n : Nat} (hp : p.Prime) (h2 : p ≠ 2)
    (hn : n ∈ [1,2,3,5,7,11,17,19,23,27]) (hd : (p : Int) ∣ (n : Int)) :
    EarlyPrime p := by
  have hpos : 0 < n ∧ n < 28 := by simp at hn; omega
  have dd := Int.natCast_dvd_natCast.mp hd
  have hp' : p < 28 := by have := Nat.le_of_dvd hpos.1 dd; omega
  have ok : ∀ p n : Fin 28, p.val.Prime → p.val ≠ 2 →
      n.val ∈ [1,2,3,5,7,11,17,19,23,27] → p.val ∣ n.val → EarlyPrime p.val := by
    unfold EarlyPrime
    decide +kernel
  exact ok ⟨p,hp'⟩ ⟨n,hpos.2⟩ hp h2 hn dd

private theorem no_2 {b ps} (h : Covers b (2::ps)) : Covers b ps :=
  drop_two h

/-- Every three-prime cover meets the fixed set {3,5,7,11,17,19,23}. -/
theorem triple_meets_small {b p q r : Nat}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (h : Covers b [p,q,r]) :
    EarlyPrime p ∨ EarlyPrime q ∨ EarlyPrime r := by
  by_cases h2 : p = 2
  · subst p
    have hh := pair_primes hq hr (no_2 h)
    simp [EarlyPrime]
    omega
  by_contra hn
  have all_nsmall (a : Nat) (ha : a ∈ [p,q,r]) : ¬ EarlyPrime a := by
    simp at ha
    rcases ha with rfl | rfl | rfl <;> tauto
  have facts (a : Nat) (ha : a ∈ [p,q,r]) : a.Prime ∧ a ≠ 2 := by
    simp at ha
    rcases ha with rfl | rfl | rfl
    · exact ⟨hp,h2⟩
    · exact ⟨hq,by have := hp.two_le; omega⟩
    · exact ⟨hr,by have := hp.two_le; omega⟩
  have impossible (a : Nat) (ha : a ∈ [p,q,r]) {n : Nat}
      (hn : n ∈ [1,2,3,5,7,11,17,19,23,27])
      (hd : (a : Int) ∣ (n : Int)) : False :=
    all_nsmall a ha (factor_small (facts a ha).1 (facts a ha).2 hn hd)
  obtain ⟨a,ha,k,hk,hkj,hd⟩ := early_of_cover h (j := 2) (by decide)
  obtain ⟨c,hc,i,hi,hij,hc'⟩ := early_of_cover h (j := 3) (by decide)
  obtain ⟨d,hd',l,hl,hlj,he⟩ := early_of_cover h (j := 4) (by decide)
  obtain ⟨e,he',s,hs,hsj,hf⟩ := early_of_cover h (j := 6) (by decide)
  have ac : a ≠ c := by
    intro eq
    subst c
    exact impossible a ha (n := 1) (by decide) (shared23 b a hk hkj hi hij hd hc')
  have ad : a ≠ d := by
    intro eq
    subst d
    rcases shared24 b a hk hkj hl hlj hd he with f | f
    · exact impossible a ha (n := 2) (by decide) f
    · exact impossible a ha (n := 3) (by decide) f
  have ae : a ≠ e := by
    intro eq
    subst e
    rcases shared26 b a hk hkj hs hsj hd hf with f | f
    · exact impossible a ha (n := 3) (by decide) f
    · exact impossible a ha (n := 7) (by decide) f
  have cd : c ≠ d := by
    intro eq
    subst d
    rcases shared34 b c hi hij hl hlj hc' he with f | f
    · exact impossible c hc (n := 1) (by decide) f
    · exact impossible c hc (n := 5) (by decide) f
  have ce : c ≠ e := by
    intro eq
    subst e
    rcases shared36 b c hi hij hs hsj hc' hf with f | f | f | f
    · exact impossible c hc (n := 2) (by decide) f
    · exact impossible c hc (n := 7) (by decide) f
    · exact impossible c hc (n := 17) (by decide) f
    · exact impossible c hc (n := 19) (by decide) f
  have de : d ≠ e := by
    intro eq
    subst e
    rcases shared46 b d hl hlj hs hsj he hf with f | f | f | f | f
    · exact impossible d hd' (n := 1) (by decide) f
    · exact impossible d hd' (n := 3) (by decide) f
    · exact impossible d hd' (n := 11) (by decide) f
    · exact impossible d hd' (n := 23) (by decide) f
    · exact impossible d hd' (n := 27) (by decide) f
  simp at ha hc hd' he'
  omega

#print axioms triple_meets_small

end ModularCovers
