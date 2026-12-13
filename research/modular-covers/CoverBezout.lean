import ModularCovers
import Mathlib.Data.Int.Basic

namespace ModularCovers

def difference (b : Int) (j k : Nat) : Int := b^j - b^k + 1

private theorem combine {p a b c u v : Int} (ha : p ∣ a) (hb : p ∣ b)
    (eq : u*a + v*b = c) : p ∣ c :=
  eq ▸ Int.dvd_add (Int.dvd_mul_of_dvd_right ha) (Int.dvd_mul_of_dvd_right hb)

private theorem bezout_2_1_3_1 (b p : Int)
    (hf : p ∣ difference b 2 1) (hg : p ∣ difference b 3 1) : p ∣ (1 : Int) := by
  apply combine hf hg (u := 2 - b^2) (v := b - 1)
  unfold difference
  grind only

private theorem bezout_2_1_3_2 (b p : Int)
    (hf : p ∣ difference b 2 1) (hg : p ∣ difference b 3 2) : p ∣ (1 : Int) := by
  apply combine hf hg (u := 1 - b^2) (v := b)
  unfold difference
  grind only

theorem shared23 (b p : Int) {k l : Nat} (hk : 0 < k) (hkj : k < 2)
    (hl : 0 < l) (hlj : l < 3) (hf : p ∣ difference b 2 k)
    (hg : p ∣ difference b 3 l) :
    p ∣ (1 : Int) := by
  have ks : k = 1 := by omega
  have ls : l = 1 ∨ l = 2 := by omega
  obtain rfl := ks
  all_goals
    rcases ls with rfl | rfl
  all_goals first
    | exact bezout_2_1_3_1 b p hf hg
    | exact bezout_2_1_3_2 b p hf hg

private theorem bezout_2_1_4_1 (b p : Int)
    (hf : p ∣ difference b 2 1) (hg : p ∣ difference b 4 1) : p ∣ (3 : Int) := by
  apply combine hf hg (u := -2*b^3 - b^2 + b + 4) (v := 2*b - 1)
  unfold difference
  grind only

private theorem bezout_2_1_4_2 (b p : Int)
    (hf : p ∣ difference b 2 1) (hg : p ∣ difference b 4 2) : p ∣ (2 : Int) := by
  apply combine hf hg (u := -b^3 - b^2 + b + 2) (v := b)
  unfold difference
  grind only

private theorem bezout_2_1_4_3 (b p : Int)
    (hf : p ∣ difference b 2 1) (hg : p ∣ difference b 4 3) : p ∣ (3 : Int) := by
  apply combine hf hg (u := -b^3 - b^2 + b + 2) (v := b + 1)
  unfold difference
  grind only

theorem shared24 (b p : Int) {k l : Nat} (hk : 0 < k) (hkj : k < 2)
    (hl : 0 < l) (hlj : l < 4) (hf : p ∣ difference b 2 k)
    (hg : p ∣ difference b 4 l) :
    p ∣ (2 : Int) ∨ p ∣ (3 : Int) := by
  have ks : k = 1 := by omega
  have ls : l = 1 ∨ l = 2 ∨ l = 3 := by omega
  obtain rfl := ks
  all_goals
    rcases ls with rfl | rfl | rfl
  all_goals first
    | exact Or.inr (bezout_2_1_4_1 b p hf hg)
    | exact Or.inl (bezout_2_1_4_2 b p hf hg)
    | exact Or.inr (bezout_2_1_4_3 b p hf hg)

private theorem bezout_2_1_5_1 (b p : Int)
    (hf : p ∣ difference b 2 1) (hg : p ∣ difference b 5 1) : p ∣ (2 : Int) := by
  apply combine hf hg (u := -b^4 - b^3 + b + 2) (v := b)
  unfold difference
  grind only

private theorem bezout_2_1_5_2 (b p : Int)
    (hf : p ∣ difference b 2 1) (hg : p ∣ difference b 5 2) : p ∣ (7 : Int) := by
  apply combine hf hg (u := -2*b^4 - 3*b^3 - b^2 + 4*b + 6) (v := 2*b + 1)
  unfold difference
  grind only

private theorem bezout_2_1_5_3 (b p : Int)
    (hf : p ∣ difference b 2 1) (hg : p ∣ difference b 5 3) : p ∣ (7 : Int) := by
  apply combine hf hg (u := -b^4 - 3*b^3 - b^2 + 4*b + 5) (v := b + 2)
  unfold difference
  grind only

private theorem bezout_2_1_5_4 (b p : Int)
    (hf : p ∣ difference b 2 1) (hg : p ∣ difference b 5 4) : p ∣ (2 : Int) := by
  apply combine hf hg (u := -b^3 + b + 1) (v := 1)
  unfold difference
  grind only

theorem shared25 (b p : Int) {k l : Nat} (hk : 0 < k) (hkj : k < 2)
    (hl : 0 < l) (hlj : l < 5) (hf : p ∣ difference b 2 k)
    (hg : p ∣ difference b 5 l) :
    p ∣ (2 : Int) ∨ p ∣ (7 : Int) := by
  have ks : k = 1 := by omega
  have ls : l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 := by omega
  obtain rfl := ks
  all_goals
    rcases ls with rfl | rfl | rfl | rfl
  all_goals first
    | exact Or.inl (bezout_2_1_5_1 b p hf hg)
    | exact Or.inr (bezout_2_1_5_2 b p hf hg)
    | exact Or.inr (bezout_2_1_5_3 b p hf hg)
    | exact Or.inl (bezout_2_1_5_4 b p hf hg)

private theorem bezout_2_1_6_1 (b p : Int)
    (hf : p ∣ difference b 2 1) (hg : p ∣ difference b 6 1) : p ∣ (3 : Int) := by
  apply combine hf hg (u := -b^5 - 2*b^4 - b^3 + b^2 + 2*b + 2) (v := b + 1)
  unfold difference
  grind only

private theorem bezout_2_1_6_2 (b p : Int)
    (hf : p ∣ difference b 2 1) (hg : p ∣ difference b 6 2) : p ∣ (7 : Int) := by
  apply combine hf hg (u := -b^5 - 3*b^4 - 2*b^3 + b^2 + 4*b + 5) (v := b + 2)
  unfold difference
  grind only

private theorem bezout_2_1_6_3 (b p : Int)
    (hf : p ∣ difference b 2 1) (hg : p ∣ difference b 6 3) : p ∣ (3 : Int) := by
  apply combine hf hg (u := -b^4 - b^3 + 2*b + 2) (v := 1)
  unfold difference
  grind only

private theorem bezout_2_1_6_4 (b p : Int)
    (hf : p ∣ difference b 2 1) (hg : p ∣ difference b 6 4) : p ∣ (7 : Int) := by
  apply combine hf hg (u := b^5 - 2*b^4 - 4*b^3 + b^2 + 5*b + 4) (v := 3 - b)
  unfold difference
  grind only

private theorem bezout_2_1_6_5 (b p : Int)
    (hf : p ∣ difference b 2 1) (hg : p ∣ difference b 6 5) : p ∣ (3 : Int) := by
  apply combine hf hg (u := b^5 - 2*b^4 - b^3 + b^2 + 2*b + 1) (v := 2 - b)
  unfold difference
  grind only

theorem shared26 (b p : Int) {k l : Nat} (hk : 0 < k) (hkj : k < 2)
    (hl : 0 < l) (hlj : l < 6) (hf : p ∣ difference b 2 k)
    (hg : p ∣ difference b 6 l) :
    p ∣ (3 : Int) ∨ p ∣ (7 : Int) := by
  have ks : k = 1 := by omega
  have ls : l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5 := by omega
  obtain rfl := ks
  all_goals
    rcases ls with rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact Or.inl (bezout_2_1_6_1 b p hf hg)
    | exact Or.inr (bezout_2_1_6_2 b p hf hg)
    | exact Or.inl (bezout_2_1_6_3 b p hf hg)
    | exact Or.inr (bezout_2_1_6_4 b p hf hg)
    | exact Or.inl (bezout_2_1_6_5 b p hf hg)

private theorem bezout_3_1_4_1 (b p : Int)
    (hf : p ∣ difference b 3 1) (hg : p ∣ difference b 4 1) : p ∣ (1 : Int) := by
  apply combine hf hg (u := -2*b^3 - b^2 + 3) (v := 2*b^2 + b - 2)
  unfold difference
  grind only

private theorem bezout_3_1_4_2 (b p : Int)
    (hf : p ∣ difference b 3 1) (hg : p ∣ difference b 4 2) : p ∣ (1 : Int) := by
  apply combine hf hg (u := -b^3 - b^2 + 1) (v := b^2 + b)
  unfold difference
  grind only

private theorem bezout_3_1_4_3 (b p : Int)
    (hf : p ∣ difference b 3 1) (hg : p ∣ difference b 4 3) : p ∣ (5 : Int) := by
  apply combine hf hg (u := -b^3 - 2*b^2 - b + 2) (v := b^2 + 3*b + 3)
  unfold difference
  grind only

private theorem bezout_3_2_4_1 (b p : Int)
    (hf : p ∣ difference b 3 2) (hg : p ∣ difference b 4 1) : p ∣ (5 : Int) := by
  apply combine hf hg (u := -2*b^3 + b^2 + 2*b + 6) (v := 2*b^2 - 3*b - 1)
  unfold difference
  grind only

private theorem bezout_3_2_4_2 (b p : Int)
    (hf : p ∣ difference b 3 2) (hg : p ∣ difference b 4 2) : p ∣ (1 : Int) := by
  apply combine hf hg (u := -b^3 + b + 1) (v := b^2 - b)
  unfold difference
  grind only

private theorem bezout_3_2_4_3 (b p : Int)
    (hf : p ∣ difference b 3 2) (hg : p ∣ difference b 4 3) : p ∣ (1 : Int) := by
  apply combine hf hg (u := 1 - b^3) (v := b^2)
  unfold difference
  grind only

theorem shared34 (b p : Int) {k l : Nat} (hk : 0 < k) (hkj : k < 3)
    (hl : 0 < l) (hlj : l < 4) (hf : p ∣ difference b 3 k)
    (hg : p ∣ difference b 4 l) :
    p ∣ (1 : Int) ∨ p ∣ (5 : Int) := by
  have ks : k = 1 ∨ k = 2 := by omega
  have ls : l = 1 ∨ l = 2 ∨ l = 3 := by omega
  rcases ks with rfl | rfl
  all_goals
    rcases ls with rfl | rfl | rfl
  all_goals first
    | exact Or.inl (bezout_3_1_4_1 b p hf hg)
    | exact Or.inl (bezout_3_1_4_2 b p hf hg)
    | exact Or.inr (bezout_3_1_4_3 b p hf hg)
    | exact Or.inr (bezout_3_2_4_1 b p hf hg)
    | exact Or.inl (bezout_3_2_4_2 b p hf hg)
    | exact Or.inl (bezout_3_2_4_3 b p hf hg)

private theorem bezout_3_1_5_1 (b p : Int)
    (hf : p ∣ difference b 3 1) (hg : p ∣ difference b 5 1) : p ∣ (1 : Int) := by
  apply combine hf hg (u := -b^4 - b^3 + 2) (v := b^2 + b - 1)
  unfold difference
  grind only

private theorem bezout_3_1_5_2 (b p : Int)
    (hf : p ∣ difference b 3 1) (hg : p ∣ difference b 5 2) : p ∣ (5 : Int) := by
  apply combine hf hg (u := -3*b^4 - 4*b^3 - 2*b^2 + 2*b + 6) (v := 3*b^2 + 4*b - 1)
  unfold difference
  grind only

private theorem bezout_3_1_5_3 (b p : Int)
    (hf : p ∣ difference b 3 1) (hg : p ∣ difference b 5 3) : p ∣ (1 : Int) := by
  apply combine hf hg (u := 1 - b^3) (v := b)
  unfold difference
  grind only

private theorem bezout_3_1_5_4 (b p : Int)
    (hf : p ∣ difference b 3 1) (hg : p ∣ difference b 5 4) : p ∣ (2 : Int) := by
  apply combine hf hg (u := 1 - b^3) (v := b + 1)
  unfold difference
  grind only

private theorem bezout_3_2_5_1 (b p : Int)
    (hf : p ∣ difference b 3 2) (hg : p ∣ difference b 5 1) : p ∣ (2 : Int) := by
  apply combine hf hg (u := -b^4 + b + 2) (v := b^2 - b)
  unfold difference
  grind only

private theorem bezout_3_2_5_2 (b p : Int)
    (hf : p ∣ difference b 3 2) (hg : p ∣ difference b 5 2) : p ∣ (1 : Int) := by
  apply combine hf hg (u := -2*b^4 + b^3 - b^2 + 3*b - 1) (v := 2*b^2 - 3*b + 2)
  unfold difference
  grind only

private theorem bezout_3_2_5_3 (b p : Int)
    (hf : p ∣ difference b 3 2) (hg : p ∣ difference b 5 3) : p ∣ (5 : Int) := by
  apply combine hf hg (u := -3*b^4 - b^3 + b^2 + 2*b + 4) (v := 3*b^2 - 2*b + 1)
  unfold difference
  grind only

private theorem bezout_3_2_5_4 (b p : Int)
    (hf : p ∣ difference b 3 2) (hg : p ∣ difference b 5 4) : p ∣ (1 : Int) := by
  apply combine hf hg (u := -b^4 + b^3 - b^2 + b) (v := b^2 - b + 1)
  unfold difference
  grind only

theorem shared35 (b p : Int) {k l : Nat} (hk : 0 < k) (hkj : k < 3)
    (hl : 0 < l) (hlj : l < 5) (hf : p ∣ difference b 3 k)
    (hg : p ∣ difference b 5 l) :
    p ∣ (1 : Int) ∨ p ∣ (2 : Int) ∨ p ∣ (5 : Int) := by
  have ks : k = 1 ∨ k = 2 := by omega
  have ls : l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 := by omega
  rcases ks with rfl | rfl
  all_goals
    rcases ls with rfl | rfl | rfl | rfl
  all_goals first
    | exact Or.inl (bezout_3_1_5_1 b p hf hg)
    | exact Or.inr (Or.inr (bezout_3_1_5_2 b p hf hg))
    | exact Or.inl (bezout_3_1_5_3 b p hf hg)
    | exact Or.inr (Or.inl (bezout_3_1_5_4 b p hf hg))
    | exact Or.inr (Or.inl (bezout_3_2_5_1 b p hf hg))
    | exact Or.inl (bezout_3_2_5_2 b p hf hg)
    | exact Or.inr (Or.inr (bezout_3_2_5_3 b p hf hg))
    | exact Or.inl (bezout_3_2_5_4 b p hf hg)

end ModularCovers
