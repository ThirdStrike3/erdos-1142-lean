"""Emit bounded Lean classifications for bases four and five."""
import argparse
import json
from math import isqrt

from generate_ternary import ROOT, render
from power_search import LIMIT, branches, patterns, plan, powers, small_primes

ENDS = {4: 18, 5: 20}


def groups(e):
    return [(0, e-3)] + [(k, k+1) for k in range(e-3, e)]


def modules():
    for b, e in ENDS.items():
        yield f"Base{b}Terms"
        for _, end in groups(e):
            yield f"Base{b}To{end}"
        yield f"Base{b}"


def witness(b, n, terms):
    if n in terms:
        return 0, 1
    diffs = [n-x for x in powers(b, n)]
    if diffs[-1] == 1:
        return 1, len(diffs)
    for p in small_primes():
        for i, d in enumerate(diffs, 1):
            if d > p and d % p == 0:
                return p, i
    for i, d in enumerate(diffs, 1):
        for p in range(100001, isqrt(d)+1, 2):
            if d % p == 0:
                return p, i
    raise ValueError(f"unlisted term {n}")


def lookup(pairs):
    if not pairs:
        return "0"
    if len(pairs) == 1:
        return hex(pairs[0][1])
    m = len(pairs)//2
    return f"(if a < {pairs[m][0]} then\n  {lookup(pairs[:m])} else\n  {lookup(pairs[m:])})"


def band(b, k, terms):
    lo = b**k + LIMIT + 1 if k else b+1
    stop = b**(k+1) + (1 if k+1 == ENDS[b] else LIMIT+1)
    return render_interval(b, k, terms, lo, stop)


def render_interval(b, k, terms, lo, stop):
    wheel, rows, d = plan(b, k, stop-lo, 1 << 23) if k else ([], [], 1)
    wheel.sort(key=lambda r: len(r[1]))
    width = (stop-1-lo)//d + 1
    masks = list(patterns(rows, d, width))
    tiles = [(p, mask % (1 << p), inv, ((width+p-1)//p).bit_length())
             for p, inv, mask in masks]
    pairs = []
    fuel = 0
    for a in branches(lo, stop, wheel):
        live = (1 << ((stop-1-a)//d+1))-1
        for p, inv, mask in masks:
            live &= mask >> (a*inv % p)
            if not live:
                break
        code = count = 0
        while live:
            j = live.bit_length()-1
            live ^= 1 << j
            p, i = witness(b, a+d*j, terms)
            assert j < 2**24 and 0 < i < 32 and p < 2**24
            code = (code << 53) | (p << 29) | (i << 24) | j
            count += 1
        if code:
            pairs.append((a, code))
            fuel = max(fuel, count)
    return render(b, k, lo, stop, wheel, tiles, width, lookup=(fuel, lookup(sorted(pairs))))


def sources(b, e):
    path = ROOT / f"verification/powers/base{b}.jsonl"
    terms = [n for line in path.read_text().splitlines()
             for n, status in json.loads(line)["hits"] if status == 2]
    header = (f"namespace Base{b}\nopen Sieve PowerCover PowerRelations Listed\n"
              "set_option maxRecDepth 16384\nset_option maxHeartbeats 0\n"
              "set_option Elab.async false\n")
    footer = f"end Base{b}\n"
    yield f"Base{b}Terms", (f"import ListedCover\n{header}\ndef terms : List Nat := {terms}\n"
                            f"theorem positive : terms.all (accepts {b}) := by decide +kernel\n{footer}")
    imports = []
    for start, end in groups(e):
        imports.append(f"import Base{b}To{end}")
        yield f"Base{b}To{end}", "\n".join([f"import Base{b}Terms", header,
            *(band(b, k, set(terms)) for k in range(start, end)), footer])
    proof = "Band0.complete"
    for k in range(1, e):
        proof = f"(Listed.join {proof} Band{k}.complete)"
    name = "A100348" if b == 4 else "A067529"
    rel, alias, extra = (("A067528_iff", "A067528", "5 ∨ n = 17") if b == 4
                         else ("base5_iff", "relaxed", "6"))
    yield f"Base{b}", "\n".join([*imports, header,
        f"theorem {name} {{n : Nat}} (hn : n ≤ {b}^{e}) : Strict {b} n ↔ n ∈ terms :=",
        f"  Listed.classify (by decide) {proof} positive hn", "",
        f"theorem {alias} {{n : Nat}} (hn : n ≤ {b}^{e}) :",
        f"    Relaxed {b} n ↔ n ∈ terms ∨ n = {extra} := by",
        f"  rw [{rel}, {name} hn]", "", f"#print axioms {name}", f"#print axioms {alias}", footer])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    for base, end in ENDS.items():
        for name, source in sources(base, end):
            path = ROOT / f"{name}.lean"
            if args.check:
                if path.read_bytes() != source.encode():
                    raise SystemExit(f"certificate differs: {path.name}")
            else:
                path.write_bytes(source.encode())
            print(name, flush=True)
