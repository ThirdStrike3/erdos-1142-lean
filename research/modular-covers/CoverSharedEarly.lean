import CoverBezout
import Mathlib.Data.Int.Basic

namespace ModularCovers


private theorem combine {p a b c u v : Int} (ha : p ∣ a) (hb : p ∣ b)
    (eq : u*a + v*b = c) : p ∣ c :=
  eq ▸ Int.dvd_add (Int.dvd_mul_of_dvd_right ha) (Int.dvd_mul_of_dvd_right hb)

private theorem bezout_3_1_6_1 (b p : Int)
    (hf : p ∣ difference b 3 1) (hg : p ∣ difference b 6 1) : p ∣ (7 : Int) := by
  apply combine hf hg (u := -6*b^5 - 5*b^4 - 3*b^3 + b^2 + 2*b + 10) (v := 6*b^2 + 5*b - 3)
  unfold difference
  grind only

private theorem bezout_3_1_6_2 (b p : Int)
    (hf : p ∣ difference b 3 1) (hg : p ∣ difference b 6 2) : p ∣ (2 : Int) := by
  apply combine hf hg (u := -b^5 - b^4 - b^3 + b + 2) (v := b^2 + b)
  unfold difference
  grind only

private theorem bezout_3_1_6_3 (b p : Int)
    (hf : p ∣ difference b 3 1) (hg : p ∣ difference b 6 3) : p ∣ (19 : Int) := by
  apply combine hf hg (u := -5*b^5 - 8*b^4 - 9*b^3 + 2*b^2 + 7*b + 15) (v := 5*b^2 + 8*b + 4)
  unfold difference
  grind only

private theorem bezout_3_1_6_4 (b p : Int)
    (hf : p ∣ difference b 3 1) (hg : p ∣ difference b 6 4) : p ∣ (7 : Int) := by
  apply combine hf hg (u := -b^5 - 2*b^4 - 3*b^3 + b^2 + 2*b + 4) (v := b^2 + 2*b + 3)
  unfold difference
  grind only

private theorem bezout_3_1_6_5 (b p : Int)
    (hf : p ∣ difference b 3 1) (hg : p ∣ difference b 6 5) : p ∣ (17 : Int) := by
  apply combine hf hg (u := b^5 - 6*b^4 - 4*b^3 + 3*b^2 + 2*b + 7) (v := -b^2 + 5*b + 10)
  unfold difference
  grind only

private theorem bezout_3_2_6_1 (b p : Int)
    (hf : p ∣ difference b 3 2) (hg : p ∣ difference b 6 1) : p ∣ (17 : Int) := by
  apply combine hf hg (u := -7*b^5 - 2*b^4 - 3*b^3 + 4*b^2 + 6*b + 16) (v := 7*b^2 - 5*b + 1)
  unfold difference
  grind only

private theorem bezout_3_2_6_2 (b p : Int)
    (hf : p ∣ difference b 3 2) (hg : p ∣ difference b 6 2) : p ∣ (7 : Int) := by
  apply combine hf hg (u := -5*b^5 + b^4 - 3*b^3 + 2*b^2 + 6*b + 3) (v := 5*b^2 - 6*b + 4)
  unfold difference
  grind only

private theorem bezout_3_2_6_3 (b p : Int)
    (hf : p ∣ difference b 3 2) (hg : p ∣ difference b 6 3) : p ∣ (19 : Int) := by
  apply combine hf hg (u := -7*b^5 - 2*b^4 - 6*b^3 + 8*b^2 + 5*b + 15) (v := 7*b^2 - 5*b + 4)
  unfold difference
  grind only

private theorem bezout_3_2_6_4 (b p : Int)
    (hf : p ∣ difference b 3 2) (hg : p ∣ difference b 6 4) : p ∣ (2 : Int) := by
  apply combine hf hg (u := -b^5 + b + 1) (v := b^2 - b + 1)
  unfold difference
  grind only

private theorem bezout_3_2_6_5 (b p : Int)
    (hf : p ∣ difference b 3 2) (hg : p ∣ difference b 6 5) : p ∣ (7 : Int) := by
  apply combine hf hg (u := -2*b^5 + b^4 - 3*b^3 + 2*b^2 + b + 4) (v := 2*b^2 - b + 3)
  unfold difference
  grind only

theorem shared36 (b p : Int) {k l : Nat} (hk : 0 < k) (hkj : k < 3)
    (hl : 0 < l) (hlj : l < 6) (hf : p ∣ difference b 3 k)
    (hg : p ∣ difference b 6 l) :
    p ∣ (2 : Int) ∨ p ∣ (7 : Int) ∨ p ∣ (17 : Int) ∨ p ∣ (19 : Int) := by
  have ks : k = 1 ∨ k = 2 := by omega
  have ls : l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5 := by omega
  rcases ks with rfl | rfl
  all_goals
    rcases ls with rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact Or.inr (Or.inl (bezout_3_1_6_1 b p hf hg))
    | exact Or.inl (bezout_3_1_6_2 b p hf hg)
    | exact Or.inr (Or.inr (Or.inr (bezout_3_1_6_3 b p hf hg)))
    | exact Or.inr (Or.inl (bezout_3_1_6_4 b p hf hg))
    | exact Or.inr (Or.inr (Or.inl (bezout_3_1_6_5 b p hf hg)))
    | exact Or.inr (Or.inr (Or.inl (bezout_3_2_6_1 b p hf hg)))
    | exact Or.inr (Or.inl (bezout_3_2_6_2 b p hf hg))
    | exact Or.inr (Or.inr (Or.inr (bezout_3_2_6_3 b p hf hg)))
    | exact Or.inl (bezout_3_2_6_4 b p hf hg)
    | exact Or.inr (Or.inl (bezout_3_2_6_5 b p hf hg))

private theorem bezout_4_1_6_1 (b p : Int)
    (hf : p ∣ difference b 4 1) (hg : p ∣ difference b 6 1) : p ∣ (3 : Int) := by
  apply combine hf hg (u := -5*b^5 - 4*b^4 - 2*b^3 - b^2 + b + 7) (v := 5*b^3 + 4*b^2 + 2*b - 4)
  unfold difference
  grind only

private theorem bezout_4_1_6_2 (b p : Int)
    (hf : p ∣ difference b 4 1) (hg : p ∣ difference b 6 2) : p ∣ (11 : Int) := by
  apply combine hf hg (u := -8*b^5 - 10*b^4 - 7*b^3 - 6*b^2 + 6*b + 13) (v := 8*b^3 + 10*b^2 + 7*b - 2)
  unfold difference
  grind only

private theorem bezout_4_1_6_3 (b p : Int)
    (hf : p ∣ difference b 4 1) (hg : p ∣ difference b 6 3) : p ∣ (3 : Int) := by
  apply combine hf hg (u := -b^5 - 2*b^4 - b^3 - b^2 + b + 2) (v := b^3 + 2*b^2 + b + 1)
  unfold difference
  grind only

private theorem bezout_4_1_6_4 (b p : Int)
    (hf : p ∣ difference b 4 1) (hg : p ∣ difference b 6 4) : p ∣ (23 : Int) := by
  apply combine hf hg (u := -2*b^5 - 8*b^4 - 7*b^3 - 5*b^2 + 3*b + 12) (v := 2*b^3 + 8*b^2 + 9*b + 11)
  unfold difference
  grind only

private theorem bezout_4_1_6_5 (b p : Int)
    (hf : p ∣ difference b 4 1) (hg : p ∣ difference b 6 5) : p ∣ (27 : Int) := by
  apply combine hf hg (u := 4*b^5 - 11*b^4 - b^3 - 5*b^2 + 2*b + 10) (v := -4*b^3 + 7*b^2 + 8*b + 17)
  unfold difference
  grind only

private theorem bezout_4_2_6_1 (b p : Int)
    (hf : p ∣ difference b 4 2) (hg : p ∣ difference b 6 1) : p ∣ (1 : Int) := by
  apply combine hf hg (u := -b^5 + b + 1) (v := b^3 - b)
  unfold difference
  grind only

private theorem bezout_4_2_6_2 (b p : Int)
    (hf : p ∣ difference b 4 2) (hg : p ∣ difference b 6 2) : p ∣ (1 : Int) := by
  apply combine hf hg (u := 2 - b^4) (v := b^2 - 1)
  unfold difference
  grind only

private theorem bezout_4_2_6_3 (b p : Int)
    (hf : p ∣ difference b 4 2) (hg : p ∣ difference b 6 3) : p ∣ (1 : Int) := by
  apply combine hf hg (u := -b^5 - b^3 + b^2 + 1) (v := b^3)
  unfold difference
  grind only

private theorem bezout_4_2_6_4 (b p : Int)
    (hf : p ∣ difference b 4 2) (hg : p ∣ difference b 6 4) : p ∣ (1 : Int) := by
  apply combine hf hg (u := 1 - b^4) (v := b^2)
  unfold difference
  grind only

private theorem bezout_4_2_6_5 (b p : Int)
    (hf : p ∣ difference b 4 2) (hg : p ∣ difference b 6 5) : p ∣ (1 : Int) := by
  apply combine hf hg (u := -b^3 + b^2 - b + 1) (v := b)
  unfold difference
  grind only

private theorem bezout_4_3_6_1 (b p : Int)
    (hf : p ∣ difference b 4 3) (hg : p ∣ difference b 6 1) : p ∣ (27 : Int) := by
  apply combine hf hg (u := -10*b^5 - 2*b^4 + 5*b^3 + b^2 + 11*b + 23) (v := 10*b^3 - 8*b^2 - 7*b + 4)
  unfold difference
  grind only

private theorem bezout_4_3_6_2 (b p : Int)
    (hf : p ∣ difference b 4 3) (hg : p ∣ difference b 6 2) : p ∣ (23 : Int) := by
  apply combine hf hg (u := -5*b^5 - 7*b^4 + 4*b^3 + b^2 + 11*b + 20) (v := 5*b^3 + 2*b^2 - 11*b + 3)
  unfold difference
  grind only

private theorem bezout_4_3_6_3 (b p : Int)
    (hf : p ∣ difference b 4 3) (hg : p ∣ difference b 6 3) : p ∣ (3 : Int) := by
  apply combine hf hg (u := -2*b^5 - b^4 + b^3 + b^2 + 2*b + 1) (v := 2*b^3 - b^2 - 2*b + 2)
  unfold difference
  grind only

private theorem bezout_4_3_6_4 (b p : Int)
    (hf : p ∣ difference b 4 3) (hg : p ∣ difference b 6 4) : p ∣ (11 : Int) := by
  apply combine hf hg (u := -5*b^5 - 4*b^4 + 4*b^3 + b^2 + 3*b + 9) (v := 5*b^3 - b^2 - 3*b + 2)
  unfold difference
  grind only

private theorem bezout_4_3_6_5 (b p : Int)
    (hf : p ∣ difference b 4 3) (hg : p ∣ difference b 6 5) : p ∣ (3 : Int) := by
  apply combine hf hg (u := -b^5 - b^4 + b^3 - b^2 + b + 2) (v := b^3 + b^2 - b + 1)
  unfold difference
  grind only

theorem shared46 (b p : Int) {k l : Nat} (hk : 0 < k) (hkj : k < 4)
    (hl : 0 < l) (hlj : l < 6) (hf : p ∣ difference b 4 k)
    (hg : p ∣ difference b 6 l) :
    p ∣ (1 : Int) ∨ p ∣ (3 : Int) ∨ p ∣ (11 : Int) ∨ p ∣ (23 : Int) ∨ p ∣ (27 : Int) := by
  have ks : k = 1 ∨ k = 2 ∨ k = 3 := by omega
  have ls : l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5 := by omega
  rcases ks with rfl | rfl | rfl
  all_goals
    rcases ls with rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact Or.inr (Or.inl (bezout_4_1_6_1 b p hf hg))
    | exact Or.inr (Or.inr (Or.inl (bezout_4_1_6_2 b p hf hg)))
    | exact Or.inr (Or.inl (bezout_4_1_6_3 b p hf hg))
    | exact Or.inr (Or.inr (Or.inr (Or.inl (bezout_4_1_6_4 b p hf hg))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (bezout_4_1_6_5 b p hf hg))))
    | exact Or.inl (bezout_4_2_6_1 b p hf hg)
    | exact Or.inl (bezout_4_2_6_2 b p hf hg)
    | exact Or.inl (bezout_4_2_6_3 b p hf hg)
    | exact Or.inl (bezout_4_2_6_4 b p hf hg)
    | exact Or.inl (bezout_4_2_6_5 b p hf hg)
    | exact Or.inr (Or.inr (Or.inr (Or.inr (bezout_4_3_6_1 b p hf hg))))
    | exact Or.inr (Or.inr (Or.inr (Or.inl (bezout_4_3_6_2 b p hf hg))))
    | exact Or.inr (Or.inl (bezout_4_3_6_3 b p hf hg))
    | exact Or.inr (Or.inr (Or.inl (bezout_4_3_6_4 b p hf hg)))
    | exact Or.inr (Or.inl (bezout_4_3_6_5 b p hf hg))

end ModularCovers
