"""Emit one shared table, one closed kernel computation per block, and a cover."""
from pathlib import Path
from segments import M, K, START, STOP, WIDTH, sieve, code

def generate():
    filters = []
    prefixes = [0] * len(range(START, STOP, WIDTH))
    for (p,z,d), live in sieve():
        filters.append(f"  ⟨{p}, {z}, {code(M,p,K)}, {d}⟩")
        for j, remaining in enumerate(live):
            if remaining == 0 and prefixes[j] == 0:
                prefixes[j] = len(filters)
    if any(live):
        raise ValueError("incomplete cover")
    yield """import Segment
namespace Sieve
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

def filters52 : List Row := ["""
    yield ",\n".join(filters) + "]\n"
    yield f"""theorem valid52 : filters52.all (valid {M} {K} {START} {WIDTH}) := by
  decide +kernel
"""
    names = []
    for j,a in enumerate(range(START,STOP,WIDTH)):
        b = min(STOP,a+WIDTH)
        names.append(f"part{j}")
        yield f"""theorem part{j} : Covered {M} {a} {b} :=
  segmentPrefix valid52 {prefixes[j]} {a} {b} (by decide) (by decide) (by decide +kernel)
"""
    while len(names)>1:
        names = [f"(join {names[i]} {names[i+1]})" if i+1<len(names) else names[i]
                 for i in range(0,len(names),2)]
    yield f"""theorem cover52 : Covered {M} {START} {STOP} :=
  {names[0]}

theorem exclude52 {{n : Nat}} (h : Clear n) (lo : 105 < n) (hi : n ≤ 2^52) : False := by
  by_cases small : n < 2^44
  · exact exclude h lo small
  obtain ⟨i, rfl⟩ := dvd{M} h (by omega)
  exact cover52 i (by omega) (by omega) h

#print axioms exclude52
end Sieve"""

if __name__ == "__main__":
    Path("Certificate52.lean").write_bytes(("\n".join(generate())+"\n").encode())
