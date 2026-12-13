import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.ModEq

namespace PowerRelations

def Strict (b n : Nat) : Prop :=
  b < n ∧ ∀ k : Nat, 0 < k → b^k < n → (n-b^k).Prime

def Relaxed (b n : Nat) : Prop :=
  b < n ∧ ∀ k : Nat, 0 < k → b^k < n → (n-b^k).Prime ∨ n-b^k = 1

/-- A modular witness for x, valid for any congruent n at least lo. -/
def bad (b M x lo K : Nat) (ps : List Nat) : Bool :=
  ps.any fun p => (List.range (K+1)).any fun k =>
    decide (1 < p ∧ p ∣ M ∧ 0 < k ∧ b^k + p < lo ∧ x % p = b^k % p)

private theorem reject {b M x lo K n : Nat} {ps : List Nat} (h : Relaxed b n)
    (lt : lo ≤ n) (eq : n ≡ x [MOD M]) (v : bad b M x lo K ps) : False := by
  simp only [bad, List.any_eq_true, decide_eq_true_eq] at v
  obtain ⟨p, _, k, _, hp, dvd, hk, bound, same⟩ := v
  have e : n % p = b^k % p := Eq.trans (eq.of_dvd dvd) same
  have d := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq e)
  rcases h.2 k hk (by omega) with prime | one
  · exact Nat.not_prime_of_dvd_of_lt d hp (by omega) prime
  · omega

/-- Check a finite prefix and one complete period for n = b^j + 1. -/
theorem exceptions {b M L J start : Nat} {ps : List Nat}
    (hb : 0 < b) (period : b^L ≡ 1 [MOD M])
    (early : ∀ j : Fin J, start ≤ j.val →
      bad b 0 (b^j.val+1) (b^j.val+1) J ps)
    (late : ∀ r : Fin L, bad b M (b^r.val+1) (b^J+1) J ps)
    (pos : 0 < L) {j : Nat} (hj : start ≤ j) : ¬ Relaxed b (b^j+1) := by
  intro h
  by_cases lt : j < J
  · exact reject h (Nat.le_refl _) (Nat.ModEq.refl _) (early ⟨j,lt⟩ hj)
  have eq : b^j ≡ b^(j%L) [MOD M] := by
    have e := (period.pow (j/L)).mul_left (b^(j%L))
    rwa [one_pow, Nat.mul_one, ← pow_mul, ← pow_add, Nat.mod_add_div] at e
  exact reject h (Nat.add_le_add_right (Nat.pow_le_pow_right hb (by omega : J ≤ j)) 1)
    (eq.add_right 1) (late ⟨j%L, Nat.mod_lt _ pos⟩)

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem base3 {j : Nat} (hj : 3 ≤ j) : ¬ Relaxed 3 (3^j+1) :=
  exceptions (M:=35) (L:=12) (J:=6) (ps:=[5,7])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) hj

theorem base4 {j : Nat} (hj : 3 ≤ j) : ¬ Relaxed 4 (4^j+1) :=
  exceptions (M:=7*13*19*37) (L:=18) (J:=9) (ps:=[7,13,19,37,11,31])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) hj

theorem base5 {j : Nat} (hj : 2 ≤ j) : ¬ Relaxed 5 (5^j+1) :=
  exceptions (M:=51) (L:=16) (J:=16) (ps:=[3,17,7,11,29,61])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) hj

private theorem split {b n : Nat} (h : Relaxed b n) :
    Strict b n ∨ ∃ j : Nat, 0 < j ∧ n = b^j+1 := by
  by_cases ex : ∃ j : Nat, 0 < j ∧ n = b^j+1
  · exact .inr ex
  exact .inl ⟨h.1, fun k hk ht => (h.2 k hk ht).resolve_right
    (fun e => ex ⟨k,hk,by omega⟩)⟩

private theorem weak {b n : Nat} (h : Strict b n) : Relaxed b n :=
  ⟨h.1, fun k hk ht => .inl (h.2 k hk ht)⟩

private theorem small {b n : Nat} (hb : 0 < b) (lo : b < n) (hi : n ≤ b^3)
    (ok : ∀ k : Fin 3, 0 < k.val → b^k.val < n →
      (n-b^k.val).Prime ∨ n-b^k.val = 1) : Relaxed b n := by
  refine ⟨lo, fun k hk ht => ok ⟨k,?_⟩ hk ht⟩
  by_contra! e
  have := Nat.pow_le_pow_right hb e
  omega

theorem A067528_iff (n : Nat) : Relaxed 4 n ↔ Strict 4 n ∨ n = 5 ∨ n = 17 := by
  constructor
  · intro h
    rcases split h with s | ⟨j,hj,rfl⟩
    · exact .inl s
    by_cases e : 3 ≤ j
    · exact (base4 e h).elim
    rcases (show j = 1 ∨ j = 2 by omega) with rfl | rfl <;> right <;> decide
  · rintro (s | rfl | rfl)
    · exact weak s
    all_goals apply small <;> decide +kernel

theorem base3_iff (n : Nat) : Relaxed 3 n ↔ Strict 3 n ∨ n = 4 ∨ n = 10 := by
  constructor
  · intro h
    rcases split h with s | ⟨j,hj,rfl⟩
    · exact .inl s
    by_cases e : 3 ≤ j
    · exact (base3 e h).elim
    rcases (show j = 1 ∨ j = 2 by omega) with rfl | rfl <;> right <;> decide
  · rintro (s | rfl | rfl)
    · exact weak s
    all_goals apply small <;> decide +kernel

theorem base5_iff (n : Nat) : Relaxed 5 n ↔ Strict 5 n ∨ n = 6 := by
  constructor
  · intro h
    rcases split h with s | ⟨j,hj,rfl⟩
    · exact .inl s
    by_cases e : 2 ≤ j
    · exact (base5 e h).elim
    have : j = 1 := by omega
    subst j
    right; decide
  · rintro (s | rfl)
    · exact weak s
    apply small <;> decide +kernel

#print axioms A067528_iff
#print axioms base3_iff
#print axioms base5_iff
end PowerRelations
