"""Generate the force table for 67 and the segmented certificate through 2^77."""
from pathlib import Path

from generate64 import BANDS, Band, generate_cover, select_rows


Q = 67
FORCE_BITS = 7
BAND = Band(Q, BANDS[-1].m * Q, 2**(Q - 1) + Q, 2**77, 63)


def force_code():
    exponents = {pow(2, k, Q): k for k in range(1, Q)}
    return sum(k << (FORCE_BITS * r) for r, k in exponents.items())


def generate(filters):
    yield """import Extension64
namespace Sieve
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

-- This table is only for the force step. Segment filters retain six-bit fields.
private def forceExponent67 (code r : Nat) : Nat :=
  (code >>> (7*r)) % 128

private def checkForce67 (code : Nat) : Bool :=
  (List.range 67).all fun r =>
    let k := forceExponent67 code r
    decide (r = 0 ∨ (0 < k ∧ k ≤ 66 ∧ r = 2^k % 67))
"""
    yield f"private def forceCode67 : Nat := {force_code()}\n"
    yield """/-- The strict inequality ensures the difference exceeds its divisor. -/
theorem dvd67 {n : Nat} (h : Clear n) (lo : 2^66 + 67 < n) : 67 ∣ n := by
  have ok : checkForce67 forceCode67 := by decide +kernel
  have witness := List.all_eq_true.mp ok (n % 67)
    (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  simp only [decide_eq_true_eq] at witness
  rcases witness with zero | ⟨hk, hK, residue⟩
  · exact Nat.dvd_of_mod_eq_zero zero
  · exact False.elim (h 67 _ (by decide) hk
      (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) hK) 67) lo)
      residue)

-- Removing any of the three witnesses that need seven bits invalidates the table.
"""
    for k in range(64, 67):
        residue = pow(2, k, Q)
        yield f"""example : checkForce67 (forceCode67 - {k} * 2^(7*{residue})) = false := by
  decide +kernel"""
    yield """
-- The threshold itself has the residue for exponent 66 and difference exactly 67.
example : (2^66 + 67 : Nat) % 67 = 2^66 % 67 ∧
    (2^66 + 67 : Nat) - 2^66 = 67 := by decide +kernel

theorem dvd558873012475635 {n : Nat} (h : Clear n) (lo : 2^66 + 67 < n) :
    558873012475635 ∣ n :=
  Nat.Coprime.mul_dvd_of_dvd_of_dvd (m:=8341388245905) (n:=67) (by decide)
    (dvd8341388245905 h (by omega)) (dvd67 h lo)
"""
    yield from generate_cover(BAND, filters, 77)
    yield f"""-- The last filter clears the sole surviving bit of this block.
example : block 56755133 2097152 (filters77.take 33) = 2^(57519301 - 56755133) := by
  decide +kernel

private theorem multiplierRange77 (i : Nat) :
    (2^66 + 67 < {BAND.m} * i ∧ {BAND.m} * i ≤ 2^77) ↔
      ({BAND.first} ≤ i ∧ i < {BAND.stop}) := by omega

theorem exclude77Band {{n : Nat}} (h : Clear n) (lo : 2^66 + 67 < n)
    (hi : n ≤ 2^77) : False := by
  obtain ⟨i, rfl⟩ := dvd558873012475635 h lo
  obtain ⟨first, stop⟩ := (multiplierRange77 i).mp ⟨lo, hi⟩
  exact cover77 i first stop h

#print axioms dvd67
#print axioms exclude77Band

end Sieve
"""


if __name__ == "__main__":
    filters = select_rows(BAND)
    Path("Certificate77.lean").write_bytes("\n".join(generate(filters)).encode("utf8"))
    print(BAND.m, BAND.first, BAND.stop, sum(1 for _ in BAND.blocks()), len(filters), filters[-1][0])
