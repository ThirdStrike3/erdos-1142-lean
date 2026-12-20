"""Regenerate the Lean certificate block with elementary integer arithmetic."""
from itertools import count

entries = {}


def factors(n):
    for d in count(2):
        if d*d > n:
            if n > 1:
                yield n
            return
        while n % d == 0:
            yield d
            n //= d


def visit(p):
    if p in entries:
        return
    if p < 1000:
        if list(factors(p)) != [p]:
            raise ValueError(p)
        entries[p] = "by decide +kernel"
        return
    fs = list(factors(p-1))
    for q in fs:
        visit(q)
    for a in range(2, p):
        if pow(a, p-1, p) == 1 and all(pow(a, (p-1)//q, p) != 1 for q in fs):
            proofs = ", ".join(f"p{q}" for q in fs)
            entries[p] = (f"\n  certify {p} {a} {fs}\n"
                          f"    ⟨{proofs}, trivial⟩\n"
                          "    (by rfl) (by decide +kernel) (by decide +kernel)")
            return
    raise ValueError(p)


if __name__ == "__main__":
    for k in range(1, 19):
        visit(212_973_348_315 - 4**k)
    for p, term in sorted(entries.items()):
        print(f"private theorem p{p} : Nat.Prime {p} :=", term, sep="" if term.startswith("\n") else " ")
