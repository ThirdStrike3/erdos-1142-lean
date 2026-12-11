"""Generate proof terms. No Python output is trusted by Lean."""
from search import masks, bands
from pathlib import Path

def code(m,p,K):
    exps={pow(2,k,p):k for k in range(1,K+1)}
    return sum(exps.get(m*r%p,0)<<(6*r) for r in range(p))

def generate():
    yield """import Sieve
namespace Sieve
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

theorem keep {i x m : Nat} (h : Clear (m*i)) (prev : x.testBit i)
    (p K z c d : Nat) (hp : 1 < p) (ht : 2^K + p < m*i)
    (hi : i < p * 2^d) (hc : check m p K z c) :
    (x &&& tile p z d).testBit i := by
  rw [Nat.testBit_and, Bool.and_eq_true]
  exact ⟨prev, bit_tile hi (passes h hp ht hc)⟩

theorem dead {i x : Nat} (hx : x.testBit i) (e : x = 0) : False := by
  simp [e] at hx
"""
    M=1
    for p in [3,5,11,13,19,29,37]:
        L=2**(p-1)+p
        yield f"""theorem dvd{p} {{n : Nat}} (h : Clear n) (lo : {L} < n) : {p} ∣ n :=
  force (p:={p}) (K:={p-1}) (code:={code(1,p,p-1)}) h (by decide) lo (by decide +kernel)
"""
        if M>1:
            yield f"""theorem dvd{M*p} {{n : Nat}} (h : Clear n) (lo : {L} < n) : {M*p} ∣ n :=
  Nat.Coprime.mul_dvd_of_dvd_of_dvd (m:={M}) (n:={p}) (by decide)
    (dvd{M} h (by omega)) (dvd{p} h lo)
"""
        M*=p
    for j,(lo,hi,m,K) in enumerate(bands):
        a,b=lo//m+1,hi//m+1
        yield f"""theorem band{j} {{n : Nat}} (h : Clear n) (lo : {lo} < n) (hi : n ≤ {hi}) : False := by
  obtain ⟨i, rfl⟩ := dvd{m} h (by omega)
  have b0 := inside (a:={a}) (b:={b}) (i:=i) (by omega) (by omega)"""
        for t,(p,z,s) in enumerate(masks(lo,hi,m,K)):
            d=((b-1)//p).bit_length()
            yield f"""  have b{t+1} := keep h b{t} {p} {K} {z} {code(m,p,K)} {d}
    (by decide) (by omega) (by omega) (by decide +kernel)"""
        assert s==0
        yield f'  exact dead b{t+1} (by decide +kernel)\n'
    yield """theorem exclude {n : Nat} (h : Clear n) (lo : 105 < n) (hi : n < 2^44) : False := by"""
    for j,(_,hi,_,_) in enumerate(bands[:-1]):
        yield f'  by_cases e{j} : n ≤ {hi}\n  · exact band{j} h (by omega) e{j}'
    yield f'  exact band{len(bands)-1} h (by omega) (by omega)\nend Sieve'

if __name__=='__main__':
    Path('Certificate.lean').write_bytes(('\n'.join(generate())+'\n').encode())

