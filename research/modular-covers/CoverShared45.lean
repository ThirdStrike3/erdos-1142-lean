import CoverBezout
import Mathlib.Data.Int.Basic

namespace ModularCovers


private theorem combine {p a b c u v : Int} (ha : p ∣ a) (hb : p ∣ b)
    (eq : u*a + v*b = c) : p ∣ c :=
  eq ▸ Int.dvd_add (Int.dvd_mul_of_dvd_right ha) (Int.dvd_mul_of_dvd_right hb)

private theorem bezout_2_1_9_1 (b p : Int)
    (hf : p ∣ difference b 2 1) (hg : p ∣ difference b 9 1) : p ∣ (1 : Int) := by
  apply combine hf hg (u := -b^8 + b^6 + b^5 - b^3 - b^2 + 2) (v := b - 1)
  unfold difference
  grind only

private theorem bezout_2_1_9_2 (b p : Int)
    (hf : p ∣ difference b 2 1) (hg : p ∣ difference b 9 2) : p ∣ (1 : Int) := by
  apply combine hf hg (u := -b^8 - b^7 + b^5 + b^4 - b^2 + 1) (v := b)
  unfold difference
  grind only

private theorem bezout_2_1_9_3 (b p : Int)
    (hf : p ∣ difference b 2 1) (hg : p ∣ difference b 9 3) : p ∣ (1 : Int) := by
  apply combine hf hg (u := -b^7 - b^6 + b^4 + b^3) (v := 1)
  unfold difference
  grind only

private theorem bezout_2_1_9_4 (b p : Int)
    (hf : p ∣ difference b 2 1) (hg : p ∣ difference b 9 4) : p ∣ (1 : Int) := by
  apply combine hf hg (u := b^8 - b^6 - b^5 + b^2 + b) (v := 1 - b)
  unfold difference
  grind only

private theorem bezout_2_1_9_5 (b p : Int)
    (hf : p ∣ difference b 2 1) (hg : p ∣ difference b 9 5) : p ∣ (1 : Int) := by
  apply combine hf hg (u := b^8 + b^7 - b^5 - 2*b^4 - b^3 + b^2 + 2*b + 1) (v := -b)
  unfold difference
  grind only

private theorem bezout_2_1_9_6 (b p : Int)
    (hf : p ∣ difference b 2 1) (hg : p ∣ difference b 9 6) : p ∣ (1 : Int) := by
  apply combine hf hg (u := b^7 + b^6 - 2*b^4 - 2*b^3 + 2*b + 2) (v := -1)
  unfold difference
  grind only

private theorem bezout_2_1_9_7 (b p : Int)
    (hf : p ∣ difference b 2 1) (hg : p ∣ difference b 9 7) : p ∣ (1 : Int) := by
  apply combine hf hg (u := -b^8 + 2*b^6 + b^5 - b^4 - 2*b^3 - b^2 + b + 2) (v := b - 1)
  unfold difference
  grind only

private theorem bezout_2_1_9_8 (b p : Int)
    (hf : p ∣ difference b 2 1) (hg : p ∣ difference b 9 8) : p ∣ (1 : Int) := by
  apply combine hf hg (u := -b^8 + b^6 + b^5 - b^3 - b^2 + 1) (v := b)
  unfold difference
  grind only

theorem shared29 (b p : Int) {k l : Nat} (hk : 0 < k) (hkj : k < 2)
    (hl : 0 < l) (hlj : l < 9) (hf : p ∣ difference b 2 k)
    (hg : p ∣ difference b 9 l) :
    p ∣ (1 : Int) := by
  have ks : k = 1 := by omega
  have ls : l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5 ∨ l = 6 ∨ l = 7 ∨ l = 8 := by omega
  obtain rfl := ks
  all_goals
    rcases ls with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact bezout_2_1_9_1 b p hf hg
    | exact bezout_2_1_9_2 b p hf hg
    | exact bezout_2_1_9_3 b p hf hg
    | exact bezout_2_1_9_4 b p hf hg
    | exact bezout_2_1_9_5 b p hf hg
    | exact bezout_2_1_9_6 b p hf hg
    | exact bezout_2_1_9_7 b p hf hg
    | exact bezout_2_1_9_8 b p hf hg

private theorem bezout_4_1_5_1 (b p : Int)
    (hf : p ∣ difference b 4 1) (hg : p ∣ difference b 5 1) : p ∣ (1 : Int) := by
  apply combine hf hg (u := -3*b^4 - 2*b^3 - b^2 + 4) (v := 3*b^3 + 2*b^2 + b - 3)
  unfold difference
  grind only

private theorem bezout_4_1_5_2 (b p : Int)
    (hf : p ∣ difference b 4 1) (hg : p ∣ difference b 5 2) : p ∣ (1 : Int) := by
  apply combine hf hg (u := -b^4 - b^3 - b^2 + 1) (v := b^3 + b^2 + b)
  unfold difference
  grind only

private theorem bezout_4_1_5_3 (b p : Int)
    (hf : p ∣ difference b 4 1) (hg : p ∣ difference b 5 3) : p ∣ (5 : Int) := by
  apply combine hf hg (u := -b^4 - 2*b^3 - 3*b^2 - b + 3) (v := b^3 + 2*b^2 + 4*b + 2)
  unfold difference
  grind only

private theorem bezout_4_1_5_4 (b p : Int)
    (hf : p ∣ difference b 4 1) (hg : p ∣ difference b 5 4) : p ∣ (17 : Int) := by
  apply combine hf hg (u := b^4 - 4*b^3 - 5*b^2 - 2*b + 6) (v := -b^3 + 3*b^2 + 8*b + 11)
  unfold difference
  grind only

private theorem bezout_4_2_5_1 (b p : Int)
    (hf : p ∣ difference b 4 2) (hg : p ∣ difference b 5 1) : p ∣ (2 : Int) := by
  apply combine hf hg (u := -b^4 + b^2 + b + 3) (v := b^3 - 2*b - 1)
  unfold difference
  grind only

private theorem bezout_4_2_5_2 (b p : Int)
    (hf : p ∣ difference b 4 2) (hg : p ∣ difference b 5 2) : p ∣ (1 : Int) := by
  apply combine hf hg (u := -b^4 - b^3 + b + 2) (v := b^3 + b^2 - b - 1)
  unfold difference
  grind only

private theorem bezout_4_2_5_3 (b p : Int)
    (hf : p ∣ difference b 4 2) (hg : p ∣ difference b 5 3) : p ∣ (1 : Int) := by
  apply combine hf hg (u := -b^4 - b^3 + 1) (v := b^3 + b^2)
  unfold difference
  grind only

private theorem bezout_4_2_5_4 (b p : Int)
    (hf : p ∣ difference b 4 2) (hg : p ∣ difference b 5 4) : p ∣ (2 : Int) := by
  apply combine hf hg (u := -b^3 - b + 1) (v := b^2 + b + 1)
  unfold difference
  grind only

private theorem bezout_4_3_5_1 (b p : Int)
    (hf : p ∣ difference b 4 3) (hg : p ∣ difference b 5 1) : p ∣ (17 : Int) := by
  apply combine hf hg (u := -6*b^4 + 2*b^3 + 5*b^2 + 4*b + 16) (v := 6*b^3 - 8*b^2 - 3*b + 1)
  unfold difference
  grind only

private theorem bezout_4_3_5_2 (b p : Int)
    (hf : p ∣ difference b 4 3) (hg : p ∣ difference b 5 2) : p ∣ (5 : Int) := by
  apply combine hf hg (u := -2*b^4 - b^3 + 2*b^2 + 3*b + 4) (v := 2*b^3 - b^2 - 3*b + 1)
  unfold difference
  grind only

private theorem bezout_4_3_5_3 (b p : Int)
    (hf : p ∣ difference b 4 3) (hg : p ∣ difference b 5 3) : p ∣ (1 : Int) := by
  apply combine hf hg (u := -b^4 + b^2 + 1) (v := b^3 - b^2)
  unfold difference
  grind only

private theorem bezout_4_3_5_4 (b p : Int)
    (hf : p ∣ difference b 4 3) (hg : p ∣ difference b 5 4) : p ∣ (1 : Int) := by
  apply combine hf hg (u := 1 - b^4) (v := b^3)
  unfold difference
  grind only

theorem shared45 (b p : Int) {k l : Nat} (hk : 0 < k) (hkj : k < 4)
    (hl : 0 < l) (hlj : l < 5) (hf : p ∣ difference b 4 k)
    (hg : p ∣ difference b 5 l) :
    p ∣ (1 : Int) ∨ p ∣ (2 : Int) ∨ p ∣ (5 : Int) ∨ p ∣ (17 : Int) := by
  have ks : k = 1 ∨ k = 2 ∨ k = 3 := by omega
  have ls : l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 := by omega
  rcases ks with rfl | rfl | rfl
  all_goals
    rcases ls with rfl | rfl | rfl | rfl
  all_goals first
    | exact Or.inl (bezout_4_1_5_1 b p hf hg)
    | exact Or.inl (bezout_4_1_5_2 b p hf hg)
    | exact Or.inr (Or.inr (Or.inl (bezout_4_1_5_3 b p hf hg)))
    | exact Or.inr (Or.inr (Or.inr (bezout_4_1_5_4 b p hf hg)))
    | exact Or.inr (Or.inl (bezout_4_2_5_1 b p hf hg))
    | exact Or.inl (bezout_4_2_5_2 b p hf hg)
    | exact Or.inl (bezout_4_2_5_3 b p hf hg)
    | exact Or.inr (Or.inl (bezout_4_2_5_4 b p hf hg))
    | exact Or.inr (Or.inr (Or.inr (bezout_4_3_5_1 b p hf hg)))
    | exact Or.inr (Or.inr (Or.inl (bezout_4_3_5_2 b p hf hg)))
    | exact Or.inl (bezout_4_3_5_3 b p hf hg)
    | exact Or.inl (bezout_4_3_5_4 b p hf hg)

end ModularCovers
