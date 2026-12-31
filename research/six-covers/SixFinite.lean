import PlanSecond
namespace ModularCovers.Sieve.Plan
set_option maxRecDepth 24000
set_option maxHeartbeats 30000000
set_option Elab.async false
plan_block g1991 l2 3 1991 32
plan_block g2023 l2 3 2023 32
plan_block g2055 l2 3 2055 32
plan_block g2087 l2 3 2087 32
plan_block g2119 l2 3 2119 32
plan_block g2151 l2 3 2151 1

noncomputable def l3 : List (Block 3) := [g1991, g2023, g2055, g2087, g2119, g2151]

plan_block g2152 l3 4 2152 10

noncomputable def l4 : List (Block 4) := [g2152]

plan_block g2162 l4 5 2162 1

private def start : State :=
  (781572725841603323207274854581673706634370044598820977400,0,131071)

theorem checked : Safe 5 start := by
  exact g2162.proof _ (by decide +kernel)

theorem impossible {b : Nat} {ps a : List Nat} (ha : a ∈ Six.answers)
    (size : ps.length ≤ 5) (nd : ps.Nodup)
    (prime : ∀ p ∈ ps, p.Prime) (avoid : ∀ p ∈ ps, p ∉ a)
    (hit : ∀ j ∈ codes, ∃ p ∈ ps, Four.Hit b p (exponent j)) : False := by
  obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp ha
  have m : i ∈ List.range 17 := List.mem_range.mpr
    (by rw [show Six.answers.length = 17 by decide +kernel] at hi; exact hi)
  have l : ∀ i ∈ List.range 17, start.2.2.testBit i = true := by decide +kernel
  refine checked (b := b) (List.getElem?_eq_some_iff.mpr ⟨hi,eq⟩)
    (l _ m) size nd prime (by simp [start]) avoid ?_
  have inc : sub start.1 (Four.bits codes) = true := by decide +kernel
  intro j h
  exact hit j ((Four.bits_spec ..).mp (bit inc h))

#print axioms checked
#print axioms impossible
end ModularCovers.Sieve.Plan
