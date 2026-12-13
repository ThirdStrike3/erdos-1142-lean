"""Propose residue tables. Lean independently checks the full equivalences."""
from itertools import combinations
from math import prod

PAIRS = ((3, 5), (5, 7))
PRIMES = (3, 5, 7, 11, 13)

def passes(data, j):
    return any((powers[j] + 1) % p in powers[1:j] for p, powers in data)

def rows(ps):
    for b in range(prod(ps)):
        data = [(p, [pow(b, j, p) for j in range(73)]) for p in ps]
        if all(passes(data, j) for j in range(2, 73)):
            yield b

def list_expr(ns):
    return '[' + ', '.join(map(str, ns)) + ']'

def main():
    print('import ModularCovers\n\nnamespace ModularCovers\n')
    print('set_option maxRecDepth 32768\nset_option maxHeartbeats 0\n')
    print('''theorem screen_table {m : Nat} (hm : 0 < m) {ps : List Nat}
    (hs : ∀ p ∈ ps, p ∣ m) (ok : ∀ b : Fin m, screen b.val ps = true ↔ R b.val)
    (b : Nat) : screen b ps = true ↔ R (b % m) := by
  rw [← screen_residue (b := b) hs]
  exact ok ⟨b % m, Nat.mod_lt _ hm⟩
'''.replace('theorem screen_table', 'theorem screen_table {R : Nat → Prop}'))
    for ps in (*PAIRS, *combinations(PRIMES, 3)):
        m = prod(ps)
        r = set(rows(ps))
        subset = []
        if {3, 5} <= set(ps):
            subset.append('r % 15 ∈ [2, 8]')
            r = {b for b in r if b % 15 not in (2, 8)}
        if {5, 7} <= set(ps):
            subset.append('r % 35 ∈ [3, 12, 17, 33]')
            r = {b for b in r if b % 35 not in (3, 12, 17, 33)}
        parts = subset + (['r ∈ ' + list_expr(sorted(r))] if r else [])
        predicate = ' ∨ '.join(parts) if parts else 'False'
        name = 'screen_' + '_'.join(map(str, ps))
        print(f'theorem {name} (b : Nat) : screen b {list_expr(ps)} = true ↔')
        print(f'    (let r := b % {m}; {predicate}) := by')
        print(f'  refine screen_table (m := {m}) (R := fun r => {predicate}) (by decide) ?_ ?_ b')
        print('  · intro p hp')
        print('    simp at hp')
        print('    rcases hp with ' + ' | '.join(['rfl']*len(ps)) + ' <;> decide')
        print('  · decide +kernel\n')
    print('end ModularCovers')

if __name__ == '__main__':
    main()
