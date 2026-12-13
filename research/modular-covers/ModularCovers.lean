import PowerRelations

namespace ModularCovers

/-- Eligibility, exact divisibility, and strict properness for every candidate. -/
def Covers (b : Nat) (ps : List Nat) : Prop :=
  ∀ j, 2 ≤ j → ∃ p ∈ ps, ∃ k, 0 < k ∧ k < j ∧
    (b^j + 1) % p = b^k % p ∧ 1 < p ∧ p < b^j + 1 - b^k

def hit (b j p k : Nat) : Bool :=
  decide (0 < k ∧ (b^j + 1) % p = b^k % p)

def check (b : Nat) (ps : List Nat) (j : Nat) : Bool :=
  ps.any fun p => (List.range j).any (hit b j p)

def screen (b : Nat) (ps : List Nat) : Bool :=
  (List.range' 2 71).all (check b ps)

theorem check_iff {b ps j} : check b ps j = true ↔
    ∃ p ∈ ps, ∃ k, 0 < k ∧ k < j ∧ (b^j + 1) % p = b^k % p := by
  simp only [check, hit, List.any_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨p, hp, k, hk, hpos, hh⟩
    exact ⟨p, hp, k, hpos, hk, hh⟩
  · rintro ⟨p, hp, k, hpos, hk, hh⟩
    exact ⟨p, hp, k, hk, hpos, hh⟩

theorem screen_of_covers {b ps} (h : Covers b ps) : screen b ps = true := by
  apply List.all_eq_true.mpr
  intro j hj
  obtain ⟨i, hi, rfl⟩ := List.mem_range'.mp hj
  have lo : 2 ≤ 2 + 1 * i := by omega
  obtain ⟨p,hp,k,hk,hkj,hm,_⟩ := h (2 + 1 * i) lo
  exact check_iff.mpr ⟨p,hp,k,hk,hkj,hm⟩

private theorem low (b p : Nat) (hp : p ∈ [2,3,5,7,11,13]) :
    b^61 ≡ b [MOD p] := by
  have hn : ∀ (q : Fin 14), q.val ∈ [2,3,5,7,11,13] →
      ∀ a : Fin 13, a.val^61 % q.val = a.val % q.val := by decide +kernel
  have hp' : p < 14 := by simp at hp; omega
  -- Reduce at the actual prime, then use the checked residue table.
  have hpos : 0 < p := by simp at hp; omega
  have har : b % p < 13 := by have := Nat.mod_lt b hpos; omega
  have hr : b % p ≡ b [MOD p] := Nat.mod_modEq ..
  exact (hr.pow 61).symm.trans
    ((hn ⟨p,hp'⟩ hp ⟨b%p,har⟩).trans hr)

private theorem step (b p r : Nat) (hp : p ∈ [2,3,5,7,11,13]) (hr : 0 < r) :
    b^(r+60) ≡ b^r [MOD p] := by
  have h := (low b p hp).mul_left (b^(r-1))
  rw [← pow_add, ← pow_succ] at h
  rwa [show r - 1 + 61 = r + 60 by omega, show r - 1 + 1 = r by omega] at h

private theorem periodic (b p r : Nat) (hp : p ∈ [2,3,5,7,11,13]) (hr : 0 < r) :
    ∀ t, b^(r+60*t) ≡ b^r [MOD p] := by
  intro t
  induction t with
  | zero => simpa using Nat.ModEq.refl (b^r)
  | succ t ih =>
    rw [show r + 60 * (t+1) = (r+60*t)+60 by omega]
    exact (step b p _ hp (by omega)).trans ih

private theorem gap {b j k : Nat} (hb : 5 ≤ b) (hk : 0 < k) (hj : k < j) :
    13 < b^j + 1 - b^k := by
  have hbk : b ≤ b^k := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < b) (show 1 ≤ k by omega)
  have hpow : b^(k+1) ≤ b^j := Nat.pow_le_pow_right (by omega) hj
  rw [pow_succ] at hpow
  have hmul := Nat.mul_le_mul_left (b^k) hb
  omega

theorem covers_of_screen {b ps} (hb : 5 ≤ b)
    (hp : ∀ p ∈ ps, p ∈ [2,3,5,7,11,13]) (hs : screen b ps = true) : Covers b ps := by
  intro j hj
  let r := if j < 13 then j else 13 + (j-13)%60
  have hr : 2 ≤ r ∧ r ≤ 72 ∧ r ≤ j := by
    dsimp [r]
    split
    · omega
    · have hm := Nat.mod_le (j-13) 60
      have hh := Nat.mod_lt (j-13) (by decide : 0 < 60)
      omega
  have he : ∃ t, j = r+60*t := by
    dsimp [r]
    split
    · exact ⟨0, by omega⟩
    · have h := Nat.mod_add_div (j-13) 60
      exact ⟨(j-13)/60, by omega⟩
  obtain ⟨p,hp',k,hk,hkr,hm⟩ := check_iff.mp
    (List.all_eq_true.mp hs r (List.mem_range'.mpr ⟨r-2, by omega, by omega⟩))
  have pp := hp p hp'
  have hpos : 1 < p := by simp at pp; omega
  refine ⟨p,hp',k,hk,by omega,?_,hpos,lt_of_le_of_lt ?_ (gap hb hk (by omega))⟩
  · have h' : b^j ≡ b^r [MOD p] := by
      obtain ⟨t,ht⟩ := he
      rw [ht]
      exact periodic b p r (hp p hp') (by omega) t
    exact (h'.add_right 1).trans hm
  · have := hp p hp'
    simp at this
    omega

theorem screen_residue {m b : Nat} {ps : List Nat} (hp : ∀ p ∈ ps, p ∣ m) :
    screen (b % m) ps = screen b ps := by
  unfold screen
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

theorem covers_iff_screen {b ps} (hb : 5 ≤ b)
    (hp : ∀ p ∈ ps, p ∈ [2,3,5,7,11,13]) :
    Covers b ps ↔ screen b ps = true :=
  ⟨screen_of_covers, covers_of_screen hb hp⟩

theorem no_small_base {b ps} (hb : 2 ≤ b) (hs : b < 5) : ¬ Covers b ps := by
  intro h
  obtain ⟨p,_,k,hk,hkj,he,hp,hl⟩ := h 2 (by decide)
  have : k = 1 := by omega
  subst k
  have hd := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq he)
  have bs : b = 2 ∨ b = 3 ∨ b = 4 := by omega
  rcases bs with rfl | rfl | rfl
  all_goals
    apply (Nat.not_prime_of_dvd_of_lt hd hp hl)
    decide +kernel

end ModularCovers
