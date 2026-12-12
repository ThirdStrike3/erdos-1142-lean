"""Emit the first segmented certificate with the shared batch checker."""
from pathlib import Path
from generate64 import Band, generate_cover, select_rows
from segments import M, K

BAND = Band(52, M, 2**44-1, 2**52, K)


def generate():
    yield """import Segment
namespace Sieve
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
"""
    yield from generate_cover(BAND, select_rows(BAND), 52)
    yield f"""theorem exclude52 {{n : Nat}} (h : Clear n) (lo : 105 < n) (hi : n ≤ 2^52) : False := by
  by_cases small : n < 2^44
  · exact exclude h lo small
  obtain ⟨i, rfl⟩ := dvd{M} h (by omega)
  exact cover52 i (by omega) (by omega) h

#print axioms exclude52
end Sieve"""

if __name__ == "__main__":
    Path("Certificate52.lean").write_bytes(("\n".join(generate())+"\n").encode())
