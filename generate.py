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

/-- Residues of inv * 2^k for positive exponents through K. -/
def forbidden (p inv : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => forbidden p inv k ||| 2^((inv * 2^(k+1)) % p)

def maskOK (m p K mask inv : Nat) : Bool :=
  decide (1 < p ∧ m * inv % p = 1 ∧ (mask ||| forbidden p inv K) = 2^p - 1)

theorem maskPass {m i p K mask inv : Nat}
    (h : Clear (m*i)) (ht : 2^K + p < m*i) (hc : maskOK m p K mask inv) :
    mask.testBit (i % p) := by
  obtain ⟨hp, hi, eq⟩ := of_decide_eq_true hc
  have allBits : (mask ||| forbidden p inv K).testBit (i % p) := by
    rw [eq]
    simp [Nat.mod_lt i (show 0 < p by omega)]
  rw [Nat.testBit_or, Bool.or_eq_true] at allBits
  rcases allBits with kept | bad
  · exact kept
  exfalso
  clear eq hc
  induction K with
  | zero => simp [forbidden] at bad
  | succ k ih =>
    rw [forbidden, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow,
        decide_eq_true_eq] at bad
    rcases bad with prev | e
    · exact ih (Nat.lt_of_le_of_lt (Nat.add_le_add_right
        (Nat.pow_le_pow_right (by decide) (Nat.le_succ k)) _) ht) prev
    apply h p (k+1) hp (by omega) ht
    calc
      m*i % p = m*(i%p) % p := (Nat.mul_mod_mod ..).symm
      _ = m*(inv*2^(k+1)) % p := by rw [← e, Nat.mul_mod_mod]
      _ = 2^(k+1) % p := by rw [← Nat.mul_assoc, ← Nat.mod_mul_mod, hi, Nat.one_mul]

theorem keep {i x m : Nat} (h : Clear (m*i)) (prev : x.testBit i)
    (p K z c d : Nat) (hp : 1 < p) (ht : 2^K + p < m*i)
    (hi : i < p * 2^d) (hc : check m p K z c) :
    (x &&& tile p z d).testBit i := by
  rw [Nat.testBit_and, Bool.and_eq_true]
  exact ⟨prev, bit_tile hi (passes h hp ht hc)⟩

private theorem keepMask {i x m lo stop : Nat} (h : Clear (m*i))
    (lower : lo < m*i) (upper : i < stop) (prev : x.testBit i)
    (p K z inv d : Nat)
    (bounds : 2^K + p ≤ lo ∧ stop ≤ p * 2^d) (hc : maskOK m p K z inv) :
    (x &&& tile p z d).testBit i := by
  rw [Nat.testBit_and, Bool.and_eq_true]
  exact ⟨prev, bit_tile (Nat.lt_of_lt_of_le upper bounds.2)
    (maskPass h (Nat.lt_of_le_of_lt bounds.1 lower) hc)⟩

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
  have ib : i < {b} := by omega
  have b0 := inside (a:={a}) (b:={b}) (i:=i) (by omega) ib"""
        for t,(p,z,s) in enumerate(masks(lo,hi,m,K)):
            d=((b-1)//p).bit_length()
            yield f"""  have b{t+1} := keepMask h lo ib b{t} {p} {K} {z} {pow(m,-1,p)} {d}
    (by decide) (by decide +kernel)"""
        assert s==0
        yield f'  exact dead b{t+1} (by decide +kernel)\n'
    yield """theorem exclude {n : Nat} (h : Clear n) (lo : 105 < n) (hi : n < 2^44) : False := by"""
    for j,(_,hi,_,_) in enumerate(bands[:-1]):
        yield f'  by_cases e{j} : n ≤ {hi}\n  · exact band{j} h (by omega) e{j}'
    yield f'  exact band{len(bands)-1} h (by omega) (by omega)\nend Sieve'

if __name__=='__main__':
    Path('Certificate.lean').write_bytes(('\n'.join(generate())+'\n').encode())

