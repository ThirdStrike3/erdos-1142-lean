"""Generate exact Lean coverage above the last known term of A067527."""
import argparse
from math import prod
from pathlib import Path

from power_search import LIMIT, plan, branches, patterns, powers, small_primes

BASE = 3
END = 43
GROUPS = [(6,31), (31,35), (35,37)] + [(k,k+1) for k in range(37,END)]
EXTENSION_GROUPS = [(43,44), (44,45)]
ROOT = Path(__file__).resolve().parent


def witness(n):
    for p in small_primes():
        for k, x in enumerate(powers(BASE, n), 1):
            if x+p < n and (n-x) % p == 0:
                return p, k
    raise ValueError(f"no proper divisor found at {n}")


def interval(k):
    lo = 1331 if k == 6 else BASE**k + LIMIT + 1
    stop = BASE**(k+1) + (1 if k+1 in (END, 45) else LIMIT+1)
    return lo, stop


def data(k):
    return interval_data(k, *interval(k))


def interval_data(k, lo, stop):
    wheel, rows, d = plan(BASE, k, stop-lo, 1 << 23)
    width = (stop-1-lo)//d + 1
    if k >= 37:
        # Stream large bands one progression at a time. A shorter filter
        # prefix trades bitmap work for explicit proper-divisor witnesses.
        wheel.sort(key=lambda item: len(item[1]))
        # Reorder the same factors to balance whole CRT subtrees per decision.
        if k == 40:
            wheel[-2], wheel[-1] = wheel[-1], wheel[-2]
        if k == 41:
            wheel[-3], wheel[-2] = wheel[-2], wheel[-3]
        masks = list(patterns(rows[:65], d, width))
        tiles = [(p, mask % (1 << p), inv, ((width+p-1)//p).bit_length())
                 for p,inv,mask in masks]
        hits = []
        for a in branches(lo, stop, wheel):
            live = (1 << ((stop-1-a)//d+1))-1
            for p, inv, mask in masks:
                live &= mask >> (a*inv % p)
                if not live:
                    break
            while live:
                j = live.bit_length()-1
                hits.append((a,j,*witness(a+d*j)))
                live -= 1 << j
        return wheel, tiles, hits, width
    tiles, hits = [], []
    active = [(a, (1 << ((stop-1-a)//d+1))-1) for a in branches(lo,stop,wheel)]
    for p, inv, mask in patterns(rows, d, width):
        if sum(x.bit_count() for _, x in active) <= 2:
            break
        reduced = [(a, y) for a,x in active if (y := x & (mask >> (a*inv % p)))]
        if reduced != active:
            depth = ((width+p-1)//p).bit_length()
            tiles.append((p, mask % (1 << p), inv, depth))
            active = reduced
    for a, x in active:
        while x:
            j = x.bit_length()-1
            hits.append((a, j, *witness(a+d*j)))
            x -= 1 << j
    return wheel, tiles, hits, width


def band(k):
    lo, stop = interval(k)
    wheel, tiles, hits, width = data(k)
    if k == 44:
        # Leave the sparsest nontrivial split last so a single decision can
        # cover its children within the render function's volume limit.
        wheel.sort(key=lambda row: row[0] == 53)
    return render(3, k, lo, stop, wheel, tiles, width, hits=hits)


def render(b, k, lo, stop, wheel, tiles, width, *, hits=None, lookup=None, namespace=None):
    namespace = namespace or f"Band{k}"
    lines = [f"namespace {namespace}"]
    def table(name, kind, items):
        lines.append(f"private def {name} : List {kind} := [" + ",\n  ".join(items) + "]")
    table("rs", "ProgressionRow", (f"⟨{p}, {sum(1<<r for r in kept)}, 1⟩" for p, kept in wheel))
    table("ts", "Tile", (f"⟨⟨{p}, {mask}, {inv}⟩, {depth}⟩" for p,mask,inv,depth in tiles))
    if lookup is None:
        table("ws", "Hit", (f"⟨{a}, {j}, {p}, {i}⟩" for a,j,p,i in hits))
    step = 1
    splits = []
    for p, kept in wheel:
        splits.append(f"⟨{p}, {list(kept)}, {pow(step,-1,p)}⟩")
        step *= p
    # Bound the volume of big integers retained during one kernel decision.
    cut = 0
    while width * prod(len(rs) for _,rs in wheel[cut:]) > 130_000_000 and cut < len(wheel):
        cut += 1
    table(f"ss{cut}", "Split", splits[cut:])
    for level in reversed(range(cut)):
        lines.append(f"private def ss{level} : List Split := {splits[level]} :: ss{level+1}")
    if lookup is None:
        lines.append(f"private def check := leaf {stop} ts ws")
    else:
        fuel, expr = lookup
        lines.append(f"private def codes (a : Nat) : Nat := {expr}")
        lines.append(f"private def check := checkLeaf {b} {stop} ts terms {fuel} codes")
    serial = 0
    def tree(level, a, d):
        nonlocal serial
        name = f"part{serial}"
        serial += 1
        call = f"cover check {stop} ss{level} {a} {d}"
        if level == cut or a >= stop:
            lines.append(f"private theorem {name} : {call} := by decide +kernel")
        else:
            p, kept = wheel[level]
            children = [tree(level+1, a+d*((r-a)*pow(d,-1,p) % p), d*p) for r in kept]
            expr = "true"
            for _, child in reversed(children):
                expr = f"({child} && {expr})"
            names = ", ".join(child for child,_ in children)
            proof = names if len(children)==1 else f"⟨{names}⟩"
            lines.extend([f"private theorem {name} : {call} := by",
                          "  apply cover_children", f"  change {expr} = true",
                          "  simp only [Bool.and_eq_true, and_true]",
                          f"  exact {proof}"])
        return name, call
    tree(0,lo,1)
    if lookup is not None:
        lines.extend([f"theorem complete : Band {b} {lo} {stop} terms :=",
                      f"  Listed.certify (K:={k}) (width:={width}) (rs:=rs) (ss:=ss0) (ts:=ts)",
                      f"    (fuel:={fuel}) (codes:=codes) (by decide) (by decide +kernel)",
                      "    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) part0",
                      f"end {namespace}", ""])
        return "\n".join(lines)
    lines.extend([f"theorem empty : EmptyBand 3 {lo} {stop} :=",
                  f"  certify (K:={k}) (width:={width}) (rs:=rs) (ss:=ss0) (ts:=ts) (ws:=ws)",
                  "    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)",
                  "    (by decide +kernel) (by decide +kernel) (by decide +kernel) part0",
                  f"end {namespace}", ""])
    return "\n".join(lines)


def gap43():
    # Band 42 ended at 3^43 inclusive. Until the next safe threshold,
    # reuse its exponent cap on the 467 integers after that endpoint.
    lo, stop = BASE**43 + 1, BASE**43 + LIMIT + 1
    wheel, tiles, hits, width = interval_data(42, lo, stop)
    return render(BASE, 42, lo, stop, wheel, tiles, width,
                  hits=hits, namespace="Gap43")


def source(start, end):
    return "\n".join(["import PowerCover", "open Sieve", "namespace PowerCover",
                      "set_option maxRecDepth 8192", "set_option maxHeartbeats 0",
                      "set_option Elab.async false", "",
                      *([gap43()] if start == 43 else []),
                      *(band(k) for k in range(start,end)), "end PowerCover", ""])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--module", type=int, choices=[end for _, end in GROUPS + EXTENSION_GROUPS],
                        help="generate or compare only TernaryToN")
    parser.add_argument("--check", action="store_true", help="compare without writing")
    args = parser.parse_args()
    for start, end in GROUPS + EXTENSION_GROUPS:
        if args.module is not None and args.module != end:
            continue
        path = ROOT / f"TernaryTo{end}.lean"
        expected = source(start, end).encode()
        if args.check:
            if expected != path.read_bytes():
                raise SystemExit(f"certificate differs: {path.name}")
            print(f"Checked {path.name}", flush=True)
        else:
            path.write_bytes(expected)
