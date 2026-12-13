import ModularCovers

namespace ModularCovers

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem screen_table {R : Nat → Prop} {m : Nat} (hm : 0 < m) {ps : List Nat}
    (hs : ∀ p ∈ ps, p ∣ m) (ok : ∀ b : Fin m, screen b.val ps = true ↔ R b.val)
    (b : Nat) : screen b ps = true ↔ R (b % m) := by
  rw [← screen_residue (b := b) hs]
  exact ok ⟨b % m, Nat.mod_lt _ hm⟩

theorem screen_3_5 (b : Nat) : screen b [3, 5] = true ↔
    (let r := b % 15; r % 15 ∈ [2, 8]) := by
  refine screen_table (m := 15) (R := fun r => r % 15 ∈ [2, 8]) (by decide) ?_ ?_ b
  · intro p hp
    simp at hp
    rcases hp with rfl | rfl <;> decide
  · decide +kernel

theorem screen_5_7 (b : Nat) : screen b [5, 7] = true ↔
    (let r := b % 35; r % 35 ∈ [3, 12, 17, 33]) := by
  refine screen_table (m := 35) (R := fun r => r % 35 ∈ [3, 12, 17, 33]) (by decide) ?_ ?_ b
  · intro p hp
    simp at hp
    rcases hp with rfl | rfl <;> decide
  · decide +kernel

theorem screen_3_5_7 (b : Nat) : screen b [3, 5, 7] = true ↔
    (let r := b % 105; r % 15 ∈ [2, 8] ∨ r % 35 ∈ [3, 12, 17, 33]) := by
  refine screen_table (m := 105) (R := fun r => r % 15 ∈ [2, 8] ∨ r % 35 ∈ [3, 12, 17, 33]) (by decide) ?_ ?_ b
  · intro p hp
    simp at hp
    rcases hp with rfl | rfl | rfl <;> decide
  · decide +kernel

theorem screen_3_5_11 (b : Nat) : screen b [3, 5, 11] = true ↔
    (let r := b % 165; r % 15 ∈ [2, 8]) := by
  refine screen_table (m := 165) (R := fun r => r % 15 ∈ [2, 8]) (by decide) ?_ ?_ b
  · intro p hp
    simp at hp
    rcases hp with rfl | rfl | rfl <;> decide
  · decide +kernel

theorem screen_3_5_13 (b : Nat) : screen b [3, 5, 13] = true ↔
    (let r := b % 195; r % 15 ∈ [2, 8]) := by
  refine screen_table (m := 195) (R := fun r => r % 15 ∈ [2, 8]) (by decide) ?_ ?_ b
  · intro p hp
    simp at hp
    rcases hp with rfl | rfl | rfl <;> decide
  · decide +kernel

theorem screen_3_7_11 (b : Nat) : screen b [3, 7, 11] = true ↔
    (let r := b % 231; False) := by
  refine screen_table (m := 231) (R := fun r => False) (by decide) ?_ ?_ b
  · intro p hp
    simp at hp
    rcases hp with rfl | rfl | rfl <;> decide
  · decide +kernel

theorem screen_3_7_13 (b : Nat) : screen b [3, 7, 13] = true ↔
    (let r := b % 273; False) := by
  refine screen_table (m := 273) (R := fun r => False) (by decide) ?_ ?_ b
  · intro p hp
    simp at hp
    rcases hp with rfl | rfl | rfl <;> decide
  · decide +kernel

theorem screen_3_11_13 (b : Nat) : screen b [3, 11, 13] = true ↔
    (let r := b % 429; False) := by
  refine screen_table (m := 429) (R := fun r => False) (by decide) ?_ ?_ b
  · intro p hp
    simp at hp
    rcases hp with rfl | rfl | rfl <;> decide
  · decide +kernel

theorem screen_5_7_11 (b : Nat) : screen b [5, 7, 11] = true ↔
    (let r := b % 385; r % 35 ∈ [3, 12, 17, 33]) := by
  refine screen_table (m := 385) (R := fun r => r % 35 ∈ [3, 12, 17, 33]) (by decide) ?_ ?_ b
  · intro p hp
    simp at hp
    rcases hp with rfl | rfl | rfl <;> decide
  · decide +kernel

theorem screen_5_7_13 (b : Nat) : screen b [5, 7, 13] = true ↔
    (let r := b % 455; r % 35 ∈ [3, 12, 17, 33] ∨ r ∈ [23, 88, 212, 277, 303, 368, 387, 452]) := by
  refine screen_table (m := 455) (R := fun r => r % 35 ∈ [3, 12, 17, 33] ∨ r ∈ [23, 88, 212, 277, 303, 368, 387, 452]) (by decide) ?_ ?_ b
  · intro p hp
    simp at hp
    rcases hp with rfl | rfl | rfl <;> decide
  · decide +kernel

theorem screen_5_11_13 (b : Nat) : screen b [5, 11, 13] = true ↔
    (let r := b % 715; r ∈ [17, 62, 127, 173, 238, 277, 283, 303, 348, 387, 413, 563, 602, 667, 673, 712]) := by
  refine screen_table (m := 715) (R := fun r => r ∈ [17, 62, 127, 173, 238, 277, 283, 303, 348, 387, 413, 563, 602, 667, 673, 712]) (by decide) ?_ ?_ b
  · intro p hp
    simp at hp
    rcases hp with rfl | rfl | rfl <;> decide
  · decide +kernel

theorem screen_7_11_13 (b : Nat) : screen b [7, 11, 13] = true ↔
    (let r := b % 1001; r ∈ [115, 236, 262, 306, 383, 423, 500, 544, 570, 691, 808, 852, 878, 929, 955, 999]) := by
  refine screen_table (m := 1001) (R := fun r => r ∈ [115, 236, 262, 306, 383, 423, 500, 544, 570, 691, 808, 852, 878, 929, 955, 999]) (by decide) ?_ ?_ b
  · intro p hp
    simp at hp
    rcases hp with rfl | rfl | rfl <;> decide
  · decide +kernel

end ModularCovers
