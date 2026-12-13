import CoverFamilies

namespace ModularCovers

set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def shortScreen (b : Nat) (ps : List Nat) : Bool :=
  (List.range' 2 8).all (check b ps)

private theorem prefix_residue {m b : Nat} {ps : List Nat} (hp : ∀ p ∈ ps, p ∣ m) :
    shortScreen (b % m) ps = shortScreen b ps := by
  unfold shortScreen
  apply List.all_congr rfl
  intro j
  rw [Bool.eq_iff_iff, check_iff, check_iff]
  have move (p : Nat) (hpp : p ∈ ps) (k : Nat) :
      ((b%m)^j+1)%p = ((b%m)^k)%p ↔ (b^j+1)%p = b^k%p := by
    have h : b % m ≡ b [MOD p] := (Nat.mod_modEq ..).of_dvd (hp p hpp)
    rw [show ((b%m)^j+1)%p = (b^j+1)%p from (h.pow j).add_right 1,
        show ((b%m)^k)%p = (b^k)%p from h.pow k]
  constructor
  · rintro ⟨p,hp',k,hk,hkj,h⟩
    exact ⟨p,hp',k,hk,hkj,(move p hp' k).mp h⟩
  · rintro ⟨p,hp',k,hk,hkj,h⟩
    exact ⟨p,hp',k,hk,hkj,(move p hp' k).mpr h⟩

private theorem reject_prefix {m : Nat} {ps : List Nat} (hpos : 0 < m)
    (hdiv : ∀ p ∈ ps, p ∣ m) (tab : ∀ r : Fin m, shortScreen r.val ps = false)
    (b : Nat) : ¬ Covers b ps := by
  intro cover
  have ht : shortScreen b ps = true := by
    apply List.all_eq_true.mpr
    intro j hj
    have hi : 2 ≤ j := by obtain ⟨i,hi,rfl⟩ := List.mem_range'.mp hj; omega
    obtain ⟨p,hp,k,hk,hkj,hm,_,_⟩ := cover j hi
    exact check_iff.mpr ⟨p,hp,k,hk,hkj,hm⟩
  rw [← prefix_residue hdiv] at ht
  rw [tab ⟨b % m, Nat.mod_lt _ hpos⟩] at ht
  contradiction

private theorem reject_3_11_13 (b : Nat) : ¬ Covers b [3, 11, 13] := by
  refine reject_prefix (m := 429) (by decide) ?_ ?_ b
  · intro p hp
    simp at hp
    rcases hp with rfl | rfl | rfl <;> decide
  · decide +kernel

private theorem reject_3_11_17 (b : Nat) : ¬ Covers b [3, 11, 17] := by
  refine reject_prefix (m := 561) (by decide) ?_ ?_ b
  · intro p hp
    simp at hp
    rcases hp with rfl | rfl | rfl <;> decide
  · decide +kernel

private theorem reject_3_11_19 (b : Nat) : ¬ Covers b [3, 11, 19] := by
  refine reject_prefix (m := 627) (by decide) ?_ ?_ b
  · intro p hp
    simp at hp
    rcases hp with rfl | rfl | rfl <;> decide
  · decide +kernel

private theorem reject_3_13_17 (b : Nat) : ¬ Covers b [3, 13, 17] := by
  refine reject_prefix (m := 663) (by decide) ?_ ?_ b
  · intro p hp
    simp at hp
    rcases hp with rfl | rfl | rfl <;> decide
  · decide +kernel

private theorem reject_3_13_19 (b : Nat) : ¬ Covers b [3, 13, 19] := by
  refine reject_prefix (m := 741) (by decide) ?_ ?_ b
  · intro p hp
    simp at hp
    rcases hp with rfl | rfl | rfl <;> decide
  · decide +kernel

private theorem reject_3_17_19 (b : Nat) : ¬ Covers b [3, 17, 19] := by
  refine reject_prefix (m := 969) (by decide) ?_ ?_ b
  · intro p hp
    simp at hp
    rcases hp with rfl | rfl | rfl <;> decide
  · decide +kernel

private theorem reject_11_13_17 (b : Nat) : ¬ Covers b [11, 13, 17] := by
  refine reject_prefix (m := 2431) (by decide) ?_ ?_ b
  · intro p hp
    simp at hp
    rcases hp with rfl | rfl | rfl <;> decide
  · decide +kernel

private theorem reject_11_13_19 (b : Nat) : ¬ Covers b [11, 13, 19] := by
  refine reject_prefix (m := 2717) (by decide) ?_ ?_ b
  · intro p hp
    simp at hp
    rcases hp with rfl | rfl | rfl <;> decide
  · decide +kernel

private theorem reject_11_17_19 (b : Nat) : ¬ Covers b [11, 17, 19] := by
  refine reject_prefix (m := 3553) (by decide) ?_ ?_ b
  · intro p hp
    simp at hp
    rcases hp with rfl | rfl | rfl <;> decide
  · decide +kernel

private theorem reject_13_17_19 (b : Nat) : ¬ Covers b [13, 17, 19] := by
  refine reject_prefix (m := 4199) (by decide) ?_ ?_ b
  · intro p hp
    simp at hp
    rcases hp with rfl | rfl | rfl <;> decide
  · decide +kernel

private theorem bounded {p : Nat} (hp : p.Prime) (hl : p < 23)
    (h5 : p ≠ 5) (h7 : p ≠ 7) :
    p = 2 ∨ p = 3 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 := by
  exact (by decide +kernel : ∀ x : Fin 23, x.val.Prime → x.val ≠ 5 → x.val ≠ 7 →
      x.val = 2 ∨ x.val = 3 ∨ x.val = 11 ∨ x.val = 13 ∨ x.val = 17 ∨ x.val = 19)
    ⟨p,hl⟩ hp h5 h7

/-- No triple below 23 can cover while avoiding both 5 and 7. -/
theorem avoiding57_max_ge23 {b p q r : Nat} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r)
    (hp5 : p ≠ 5) (hq5 : q ≠ 5) (hr5 : r ≠ 5)
    (hp7 : p ≠ 7) (hq7 : q ≠ 7) (hr7 : r ≠ 7)
    (h : Covers b [p,q,r]) : 23 ≤ r := by
  by_contra hlt
  by_cases h2 : p = 2
  · subst p
    have := pair_primes hq hr (drop_two h)
    omega
  · have ps := bounded hp (by omega) hp5 hp7
    have qs := bounded hq (by omega) hq5 hq7
    have rs := bounded hr (by omega) hr5 hr7
    rcases ps with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases qs with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases rs with rfl | rfl | rfl | rfl | rfl | rfl <;> try omega
    all_goals first
      | exact reject_3_11_13 b h
      | exact reject_3_11_17 b h
      | exact reject_3_11_19 b h
      | exact reject_3_13_17 b h
      | exact reject_3_13_19 b h
      | exact reject_3_17_19 b h
      | exact reject_11_13_17 b h
      | exact reject_11_13_19 b h
      | exact reject_11_17_19 b h
      | exact reject_13_17_19 b h

#print axioms avoiding57_max_ge23

end ModularCovers
