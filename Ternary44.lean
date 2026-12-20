import Ternary
import TernaryTo44

namespace PowerCover
open PowerRelations

theorem strict_of_extension {stop n : Nat} (cover : EmptyBand 3 (3^43 + 1) stop)
    (hi : n < stop) : Strict 3 n ↔ n ∈ terms := by
  by_cases old : n ≤ 3^43
  · exact A067527 old
  · constructor
    · intro h
      exact (cover n (by omega) hi ⟨h.1, fun k hk hn => Or.inl (h.2 k hk hn)⟩).elim
    · simp [terms]
      omega

/-- The first new band ends immediately before the safe exponent-44 band. -/
theorem cover44 : EmptyBand 3 (3^43 + 1) (3^44 + 468) :=
  join Gap43.empty Band43.empty

theorem A067527To44 {n : Nat} (hi : n ≤ 3^44) :
    Strict 3 n ↔ n ∈ terms :=
  strict_of_extension cover44 (by omega)

theorem relaxed3To44 {n : Nat} (hi : n ≤ 3^44) :
    Relaxed 3 n ↔ n ∈ terms ∨ n = 4 ∨ n = 10 := by
  rw [base3_iff, A067527To44 hi]

#print axioms A067527To44
#print axioms relaxed3To44

end PowerCover
