import CriticalPrimes
namespace Sieve
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

theorem targetMultipliers {n : Nat} (h : Clear n) (lo : 2^106+107 < n) (hi : n ≤ 2^128) :
    ∃ i, n = 501298473603407557935 * i ∧
      161838989518 ≤ i ∧ i < 678801921088924311 := by
  obtain ⟨i, rfl⟩ := dvd501298473603407557935 h lo
  exact ⟨i, rfl, by omega, by omega⟩

private def residueRow : ProgressionRow := ⟨131, 73786976303428141059, 1⟩

theorem residues131 {n : Nat} (h : Clear n) (lo : 2^127 + 131 < n) :
    n % 131 ∈ [0, 1, 33, 66] := by
  have hv : wideCheck 1 127 residueRow := by decide +kernel
  have mask := widePass (i:=n) (m:=1) (by simpa using h) (by simpa using lo) hv
  have cases : ∀ r : Fin 131, residueRow.mask.testBit r.val = true →
      r.val ∈ [0, 1, 33, 66] := by decide +kernel
  exact cases ⟨n % 131, Nat.mod_lt n (by decide)⟩ mask

#print axioms targetMultipliers
#print axioms residues131
end Sieve
