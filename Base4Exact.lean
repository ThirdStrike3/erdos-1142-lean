import Base4
import Base4To19
import Base4Witness

namespace FourthExtension
open PowerRelations

/-- The 101st strict term is the unique addition to the list through 4^18. -/
theorem strict_iff {n : Nat} (hi : n ≤ 4^19) :
    Strict 4 n ↔ n ∈ Base4.terms ∨ n = 212973348315 := by
  have bounded : ∀ m ∈ Base4.terms, m ≤ 4^18 := by
    have check : Base4.terms.all (fun m => decide (m ≤ 4^18)) := by decide +kernel
    intro m mem
    exact of_decide_eq_true (List.all_eq_true.mp check m mem)
  constructor
  · intro h
    by_cases lo : n ≤ 4^18
    · exact Or.inl ((Base4.A100348 lo).mp h)
    · exact Or.inr (by simpa [terms] using only n (by omega) (by omega) h)
  · rintro (mem | rfl)
    · exact (Base4.A100348 (bounded n mem)).mpr mem
    · exact Base4Witness.strict

/-- Adding 5 and 17 puts the same new term at index 103 in A067528. -/
theorem relaxed_iff {n : Nat} (hi : n ≤ 4^19) :
    Relaxed 4 n ↔ (n ∈ Base4.terms ∨ n = 212973348315) ∨ n = 5 ∨ n = 17 := by
  rw [A067528_iff, strict_iff hi]

theorem indices :
    Base4.terms.length + 1 = 101 ∧ Base4.terms.length + 3 = 103 ∧
    Base4.terms.Pairwise (· < ·) ∧ 5 ∉ Base4.terms ∧ 17 ∉ Base4.terms := by
  decide +kernel

#print axioms strict_iff
#print axioms relaxed_iff
#print axioms indices
end FourthExtension
