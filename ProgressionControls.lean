import Progression

namespace Sieve

example : maskOK 1 5 1 27 1 := by decide +kernel
example : maskOK 1 5 1 27 2 = false := by decide +kernel
example : maskOK 1 5 1 26 1 = false := by decide +kernel

example : splitChecks [⟨2, 2, 1⟩] 1 [⟨2, [], 1⟩] = false := by decide +kernel
example : splitChecks [⟨2, 2, 1⟩] 1 [⟨2, [1], 0⟩] = false := by decide +kernel

-- In [7,8), the parity split retains 7. The terminal filter removes it
-- because 7 ≡ 2 mod 5 and 2^1 + 5 = 7. This evaluates the mask only.
-- The separate validity test rejects using that filter at the equality.
example : stridedOK 2 1 [⟨5, 27, 1⟩] ⟨⟨5, 27, 0⟩, 3, 29, 2⟩ := by
  decide +kernel
example : stridedOK 2 1 [⟨5, 27, 1⟩] ⟨⟨5, 27, 0⟩, 3, 0, 2⟩ = false := by
  decide +kernel
example : stridedBlock 7 2 8 [⟨⟨5, 27, 1⟩, 3, 29, 2⟩] = 0 := by
  decide +kernel
example : stridedBlock 7 2 8 [] ≠ 0 := by decide +kernel
example : validProgression 1 1 7 ⟨5, 27, 1⟩ = false := by decide +kernel

end Sieve
