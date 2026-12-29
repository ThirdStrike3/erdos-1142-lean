"""Generate kernel Lucas proofs using the project's existing verifier."""
from math import factorial
from pathlib import Path

HERE = Path(__file__).resolve().parent
TERMS = (352028148883, 850717265263)


def factor(n):
    out = []
    d = 2
    while d*d <= n:
        while n % d == 0:
            out.append(d)
            n //= d
        d += 1
    if n > 1:
        out.append(n)
    return out


def generate():
    source = (HERE.parents[1] / 'Base4Witness.lean').read_text(encoding='utf8')
    verifier = source.split('-- Each step halves')[1].split('-- BEGIN generated')[0]
    yield 'import Mathlib.NumberTheory.LucasPrimality'
    yield 'import Mathlib.Data.Nat.Factorial.Basic'
    yield '\nnamespace FactorialWitness'
    yield '-- Each step halves' + verifier.replace('p 38','p 40')
    primes = {}

    def add(p):
        if p in primes:
            return
        fs = factor(p-1) if p>1000 else []
        for q in fs:
            add(q)
        primes[p] = fs

    for n in TERMS:
        for j in range(2, 15):
            add(n-factorial(j))
    for p, fs in sorted(primes.items()):
        prefix = f'private theorem p{p} : Nat.Prime {p} :='
        if not fs:
            yield prefix + ' by decide +kernel'
            continue
        a = next(a for a in range(2, 1000) if pow(a,p-1,p)==1 and
                 all(pow(a,(p-1)//q,p)!=1 for q in fs))
        yield prefix
        yield f'  certify {p} {a} {fs}'
        yield '    ⟨' + ''.join(f'p{q}, ' for q in fs) + 'trivial⟩'
        yield '    (by rfl) (by decide +kernel) (by decide +kernel)'
    yield """
def Member (n : ℕ) : Prop :=
  2 < n ∧ ∀ m : ℕ, 2 ≤ m → m.factorial < n →
    (n - m.factorial).Prime ∨ n - m.factorial = 1"""
    for n in TERMS:
        yield f"""
theorem member{n} : Member {n} := by
  refine ⟨by decide, ?_⟩
  intro m hm lt
  left
  have upper : m < 15 := by
    by_contra! h
    exact (by decide +kernel : ¬ Nat.factorial 15 < {n})
      (lt_of_le_of_lt (Nat.factorial_le h) lt)"""
        yield '  have cases : ' + ' ∨ '.join(f'm = {j}' for j in range(2,15)) + ' := by omega'
        yield '  rcases cases with ' + ' | '.join(['rfl']*13)
        for j in range(2,15):
            yield f'  · exact p{n-factorial(j)}'
        yield f'\n#print axioms member{n}'
    yield '\nend FactorialWitness'


if __name__ == '__main__':
    (HERE / 'FactorialWitness.lean').write_bytes(('\n'.join(generate())+'\n').encode())
