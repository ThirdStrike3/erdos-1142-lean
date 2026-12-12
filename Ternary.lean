import TernarySmall
import TernaryTo31
import TernaryTo35
import TernaryTo37
import TernaryTo38
import TernaryTo39
import TernaryTo40
import TernaryTo41
import TernaryTo42
import TernaryTo43

namespace PowerCover
open PowerRelations

private theorem bands : EmptyBand 3 1331 (3^43 + 1) :=
  join
    (join
      (join
        (join (join Band6.empty Band7.empty) (join Band8.empty Band9.empty))
        (join (join Band10.empty Band11.empty) (join Band12.empty Band13.empty)))
      (join
        (join (join Band14.empty Band15.empty) (join Band16.empty Band17.empty))
        (join (join Band18.empty Band19.empty) (join Band20.empty Band21.empty))))
    (join
      (join
        (join (join Band22.empty Band23.empty) (join Band24.empty Band25.empty))
        (join (join Band26.empty Band27.empty) (join Band28.empty Band29.empty)))
      (join
        (join
          (join (join Band30.empty Band31.empty) (join Band32.empty Band33.empty))
          (join (join Band34.empty Band35.empty) (join Band36.empty Band37.empty)))
        (join (join Band38.empty Band39.empty)
          (join Band40.empty (join Band41.empty Band42.empty)))))

/-- The complete list for OEIS A067527 up to and including 3^43. -/
theorem A067527 {n : Nat} (hi : n ≤ 3^43) :
    Strict 3 n ↔ n ∈ terms :=
  strict_of_cover bands (Nat.lt_succ_of_le hi)

/-- If the difference 1 is also admitted, precisely two terms are added. -/
theorem relaxed3 {n : Nat} (hi : n ≤ 3^43) :
    Relaxed 3 n ↔ n ∈ terms ∨ n = 4 ∨ n = 10 := by
  rw [base3_iff, A067527 hi]

-- At 12 the difference 12 - 3^2 equals 3. At 15 it equals 6.
example : hitOK 3 1 ⟨12, 0, 3, 2⟩ = false := by decide +kernel
example : hitOK 3 1 ⟨12, 3, 3, 2⟩ = true := by decide +kernel
example : hitOK 3 1 ⟨12, 3, 5, 2⟩ = false := by decide +kernel
-- The two surviving bits cannot be discharged with only one marked index.
example : leaf 17 [] [⟨15, 0, 3, 2⟩] 15 1 = false := by decide +kernel

#print axioms A067527
#print axioms relaxed3
end PowerCover
