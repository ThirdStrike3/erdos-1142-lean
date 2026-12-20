import Ternary44
import TernaryTo45

namespace PowerCover
open PowerRelations

theorem cover45 : EmptyBand 3 (3^43 + 1) (3^45 + 1) :=
  join cover44 Band44.empty

/-- The complete strict list for OEIS A067527 through 3^45 inclusive. -/
theorem A067527To45 {n : Nat} (hi : n ≤ 3^45) :
    Strict 3 n ↔ n ∈ terms :=
  strict_of_extension cover45 (Nat.lt_succ_of_le hi)

theorem relaxed3To45 {n : Nat} (hi : n ≤ 3^45) :
    Relaxed 3 n ↔ n ∈ terms ∨ n = 4 ∨ n = 10 := by
  rw [base3_iff, A067527To45 hi]

#print axioms A067527To45
#print axioms relaxed3To45

end PowerCover
