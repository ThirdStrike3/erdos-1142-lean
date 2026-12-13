import CoverTables
import CoverClassification

namespace ModularCovers

def Base35 (b : Nat) : Prop := b % 15 ∈ [2,8]
def Base57 (b : Nat) : Prop := b % 35 ∈ [3,12,17,33]
def TwoBase (b : Nat) : Prop := Base35 b ∨ Base57 b

theorem pair35 (b : Nat) (hb : 2 ≤ b) :
    Covers b [3,5] ↔ 2 < b ∧ Base35 b := by
  by_cases ht : 5 ≤ b
  · rw [covers_iff_screen ht (by simp), screen_3_5]
    simp [Base35, show 2 < b by omega]
  · have hn := no_small_base (ps := [3,5]) hb (by omega)
    have h : 2 < b ∧ Base35 b → False := by simp [Base35]; omega
    exact ⟨fun hc => (hn hc).elim, fun hc => (h hc).elim⟩

theorem pair57 (b : Nat) (hb : 2 ≤ b) :
    Covers b [5,7] ↔ 3 < b ∧ Base57 b := by
  by_cases ht : 5 ≤ b
  · rw [covers_iff_screen ht (by simp), screen_5_7]
    simp [Base57, show 3 < b by omega]
  · have hn := no_small_base (ps := [5,7]) hb (by omega)
    have h : 3 < b ∧ Base57 b → False := by simp [Base57]; omega
    exact ⟨fun hc => (hn hc).elim, fun hc => (h hc).elim⟩

theorem two_base {b p q} (hb : 2 ≤ b) (hp : p.Prime) (hq : q.Prime)
    (h : Covers b [p,q]) : TwoBase b := by
  rcases pair_primes hp hq h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact Or.inl ((pair35 b hb).mp h).2
  · exact Or.inl ((pair35 b hb).mp (swap_pair h)).2
  · exact Or.inr ((pair57 b hb).mp h).2
  · exact Or.inr ((pair57 b hb).mp (swap_pair h)).2

theorem covers_mono {b : Nat} {ps qs : List Nat}
    (incl : ∀ p ∈ ps, p ∈ qs) (h : Covers b ps) : Covers b qs := by
  intro j hj
  obtain ⟨p,hp,k,hk,hkj,he,hl,hu⟩ := h j hj
  exact ⟨p,incl p hp,k,hk,hkj,he,hl,hu⟩

theorem drop_two {b ps} (h : Covers b (2 :: ps)) : Covers b ps := by
  intro j hj
  obtain ⟨p,hp,k,hk,hkj,he,hl,hu⟩ := h j hj
  rcases List.mem_cons.mp hp with rfl | hp
  · exact (not_mod_two (by omega : 0 < j) hk he).elim
  · exact ⟨p,hp,k,hk,hkj,he,hl,hu⟩

private theorem bounded_prime {p : Nat} (hp : p.Prime) (hl : p ≤ 13) :
    p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 := by
  have tab : ∀ p : Fin 14, p.val.Prime →
      p.val = 2 ∨ p.val = 3 ∨ p.val = 5 ∨ p.val = 7 ∨ p.val = 11 ∨ p.val = 13 := by decide +kernel
  exact tab ⟨p,by omega⟩ hp

theorem triple_below13 {b p q r : Nat} (hb : 2 ≤ b) (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p < q) (hqr : q < r) (hlt : r < 13)
    (h : Covers b [p,q,r]) : TwoBase b := by
  by_cases e : p = 2
  · subst p
    exact two_base hb hq hr (drop_two h)
  · have ps := bounded_prime hp (by omega)
    have qs := bounded_prime hq (by omega)
    have rs := bounded_prime hr (by omega)
    rcases ps with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases qs with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases rs with rfl | rfl | rfl | rfl | rfl | rfl <;> try omega
    all_goals
      first
      | exact (by simpa [TwoBase, Base35, Base57,
          Nat.mod_mod_of_dvd _ (by decide : 15 ∣ 105),
          Nat.mod_mod_of_dvd _ (by decide : 35 ∣ 105)] using
          (screen_3_5_7 b).mp (screen_of_covers h))
      | exact Or.inl (by simpa [Base35, Nat.mod_mod_of_dvd _ (by decide : 15 ∣ 165)] using
          (screen_3_5_11 b).mp (screen_of_covers h))
      | exact ((screen_3_7_11 b).mp (screen_of_covers h)).elim
      | exact Or.inr (by simpa [Base57, Nat.mod_mod_of_dvd _ (by decide : 35 ∣ 385)] using
          (screen_5_7_11 b).mp (screen_of_covers h))

def Extra5713 := [23,88,212,277,303,368,387,452]
def Extra51113 := [17,62,127,173,238,277,283,303,348,387,413,563,602,667,673,712]
def Extra71113 := [115,236,262,306,383,423,500,544,570,691,808,852,878,929,955,999]

/-- Complete list of ordered triples with largest prime 13 when no pair covers. -/
theorem genuine_triple13 {b p q : Nat} (hb : 5 ≤ b) (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (hqr : q < 13) (hn : ¬ TwoBase b) :
    Covers b [p,q,13] ↔
    (p = 5 ∧ q = 7 ∧ b % 455 ∈ Extra5713) ∨
    (p = 5 ∧ q = 11 ∧ b % 715 ∈ Extra51113) ∨
    (p = 7 ∧ q = 11 ∧ b % 1001 ∈ Extra71113) := by
  by_cases e : p = 2
  · subst p
    have bad : ¬ Covers b [2,q,13] := by
      intro h
      exact hn (two_base (by omega) hq (by decide) (drop_two h))
    simp [bad]
  · have n35 : ¬ Base35 b := fun h => hn (Or.inl h)
    have n57 : ¬ Base57 b := fun h => hn (Or.inr h)
    have ps := bounded_prime hp (by omega)
    have qs := bounded_prime hq (by omega)
    rcases ps with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases qs with rfl | rfl | rfl | rfl | rfl | rfl <;> try omega
    all_goals rw [covers_iff_screen hb (by simp)]
    · rw [screen_3_5_13]
      simpa [Base35, Nat.mod_mod_of_dvd _ (by decide : 15 ∣ 195)] using n35
    · simp [screen_3_7_13]
    · simp [screen_3_11_13]
    · rw [screen_5_7_13]
      have n : b % 35 ∉ ([3,12,17,33] : List Nat) := n57
      simp [Extra5713, Nat.mod_mod_of_dvd _ (by decide : 35 ∣ 455), n, List.mem_cons]
    · simp [screen_5_11_13, Extra51113, List.mem_cons]
    · simp [screen_7_11_13, Extra71113, List.mem_cons]

/-- On bases with no two-prime cover, this is exactly the sharp max-13 locus. -/
theorem exists_genuine_triple13 {b : Nat} (hb : 5 ≤ b) (hn : ¬ TwoBase b) :
    (∃ p q, p.Prime ∧ q.Prime ∧ p < q ∧ q < 13 ∧ Covers b [p,q,13]) ↔
    b % 455 ∈ Extra5713 ∨ b % 715 ∈ Extra51113 ∨ b % 1001 ∈ Extra71113 := by
  constructor
  · rintro ⟨p,q,hp,hq,hpq,hqr,h⟩
    rcases (genuine_triple13 hb hp hq hpq hqr hn).mp h with a | a | a
    · exact Or.inl a.2.2
    · exact Or.inr (Or.inl a.2.2)
    · exact Or.inr (Or.inr a.2.2)
  · rintro (h | h | h)
    · exact ⟨5,7,by decide,by decide,by decide,by decide,
        (genuine_triple13 hb (by decide) (by decide) (by decide) (by decide) hn).mpr
          (Or.inl ⟨rfl,rfl,h⟩)⟩
    · exact ⟨5,11,by decide,by decide,by decide,by decide,
        (genuine_triple13 hb (by decide) (by decide) (by decide) (by decide) hn).mpr
          (Or.inr (Or.inl ⟨rfl,rfl,h⟩))⟩
    · exact ⟨7,11,by decide,by decide,by decide,by decide,
        (genuine_triple13 hb (by decide) (by decide) (by decide) (by decide) hn).mpr
          (Or.inr (Or.inr ⟨rfl,rfl,h⟩))⟩

theorem strict_or_first_of_cover {b n : Nat} (hb : 2 ≤ b) {ps : List Nat}
    (cover : Covers b ps) :
    PowerRelations.Relaxed b n ↔ PowerRelations.Strict b n ∨ n = b+1 := by
  constructor
  · intro h
    by_cases e : n = b+1
    · exact Or.inr e
    · refine Or.inl ⟨h.1,?_⟩
      intro j hj hlt
      rcases h.2 j hj hlt with prime | one
      · exact prime
      · have eq : n = b^j+1 := by omega
        have hj' : 2 ≤ j := by
          by_contra hh
          have : j = 1 := by omega
          subst j
          simp at eq
          exact e eq
        obtain ⟨p,_,k,hk,hkj,hm,hp,hd⟩ := cover j hj'
        subst n
        have pk := Nat.pow_le_pow_right (by omega : 0 < b) hkj.le
        have dvd := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq hm)
        rcases h.2 k hk (by omega) with prime | one
        · exact (Nat.not_prime_of_dvd_of_lt dvd hp hd prime).elim
        · omega
  · rintro (h | rfl)
    · exact ⟨h.1, fun j hj hlt => Or.inl (h.2 j hj hlt)⟩
    · refine ⟨by omega,?_⟩
      intro j hj hlt
      have h1 : j = 1 := by
        by_contra ne
        have h2 := Nat.pow_le_pow_right (by omega : 0 < b) (show 2 ≤ j by omega)
        have h3 : b+1 ≤ b^2 := by
          rw [pow_succ, pow_one]
          have hx := Nat.mul_le_mul_left b hb
          omega
        omega
      subst j
      simp

#print axioms strict_or_first_of_cover
#print axioms pair35
#print axioms pair57
#print axioms triple_below13
#print axioms genuine_triple13
#print axioms exists_genuine_triple13

end ModularCovers
