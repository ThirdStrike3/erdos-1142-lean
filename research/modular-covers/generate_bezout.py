"""Propose small Bezout identities, checked by Lean over the integers."""
from math import lcm
from sympy import Poly, gcdex, symbols

x = symbols("x")

def polynomial(j, k):
    return x**j - x**k + 1

def lean(e):
    return str(e).replace("**", "^").replace("x", "b")

def main():
    print("""import ModularCovers
import Mathlib.Data.Int.Basic

namespace ModularCovers

def difference (b : Int) (j k : Nat) : Int := b^j - b^k + 1

private theorem combine {p a b c u v : Int} (ha : p ∣ a) (hb : p ∣ b)
    (eq : u*a + v*b = c) : p ∣ c :=
  eq ▸ Int.dvd_add (Int.dvd_mul_of_dvd_right ha) (Int.dvd_mul_of_dvd_right hb)
""")
    for j, h in [(2,3), (2,4), (2,5), (2,6), (3,4), (3,5)]:
        vals = []
        for k in range(1,j):
            for l in range(1,h):
                f,g=polynomial(j,k),polynomial(h,l)
                u,v,r = gcdex(f,g,x)
                assert r==1
                C=lcm(*(int(c.q) for e in (u,v) for c in Poly(e,x).all_coeffs()))
                vals.append(C)
                print(f"""private theorem bezout_{j}_{k}_{h}_{l} (b p : Int)
    (hf : p ∣ difference b {j} {k}) (hg : p ∣ difference b {h} {l}) : p ∣ ({C} : Int) := by
  apply combine hf hg (u := {lean((u*C).expand())}) (v := {lean((v*C).expand())})
  unfold difference
  grind only
""")
        print(f'theorem shared{j}{h} (b p : Int) {{k l : Nat}} (hk : 0 < k) (hkj : k < {j})')
        print(f'    (hl : 0 < l) (hlj : l < {h}) (hf : p ∣ difference b {j} k)')
        print(f'    (hg : p ∣ difference b {h} l) :')
        print('    ' + ' ∨ '.join(f'p ∣ ({v} : Int)' for v in sorted(set(vals))) + ' := by')
        for var, lim in [('k',j),('l',h)]:
            print(f'  have {var}s : ' + ' ∨ '.join(f'{var} = {i}' for i in range(1,lim)) + ' := by omega')
        print('  ' + ('obtain rfl := ks' if j==2 else 'rcases ks with ' + ' | '.join(['rfl']*(j-1))))
        print('  all_goals')
        print('    rcases ls with '+' | '.join(['rfl']*(h-1)))
        for idx,(k,l) in enumerate((k,l) for k in range(1,j) for l in range(1,h)):
            i = sorted(set(vals)).index(vals[idx])
            last = i == len(set(vals))-1
            expr = f'bezout_{j}_{k}_{h}_{l} b p hf hg'
            if not last:
                expr = 'Or.inl (' + expr + ')'
            for _ in range(i):
                expr = 'Or.inr (' + expr + ')'
            if idx == 0:
                print('  all_goals first')
            print('    | exact '+expr)
        print()
    print('end ModularCovers')

if __name__=='__main__': main()
