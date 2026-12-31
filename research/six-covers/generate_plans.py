"""Build the finite obstruction layers used by SixFinite.lean.

Run with no options to compare both certificates, or --write to regenerate.
The search heuristic and its approximations are outside the trusted proof.
"""
from argparse import ArgumentParser
from functools import cache
from itertools import combinations
from pathlib import Path

HERE = Path(__file__).resolve().parent
TARGETS = [set(map(int, line.split())) for line in (HERE / "sets.txt").read_text().splitlines()]
COMMON = set.intersection(*TARGETS)
LATE = [351, 477, 697, 897, 924, 2856, 6732, 20475]
CODES = [j for j in range(3, 181) if j == 4 or j % 6 not in (2, 4)] + list(range(181, 189))
PRIORITY = [3, 4, 5, 6, 7, 9, 11, 12, 13, 15, 17, 18, 19, 21, 23, 25, 27, 29, 31, 33]
INITIAL = sum(1 << j for j in CODES)
ALL = (1 << len(TARGETS)) - 1
PAIRS = {}
for line in (HERE / "six-joint.txt").read_text().splitlines():
    key, roots, *_ = line.split(";")
    it = iter(map(int, roots.split()))
    PAIRS[tuple(map(int, key.split()))] = list(zip(it, it))


@cache
def option(x, p):
    # Deliberately allow every test above 90 for large primes and forget
    # their identity. Lean checks only the misses actually used below.
    seen = set()
    mask, power = 0, 1
    for j in range(1, 601 if p <= 599 else 91):
        power = power * x % p
        if (power + 1) % p in seen:
            mask |= 1 << j
        seen.add(power)
    if p > 599:
        return 0, (mask | (INITIAL >> 91 << 91)) & INITIAL
    for i, j in enumerate(LATE, 181):
        hit = (mask >> j) & 1 if j <= 600 else (pow(x, j, p) + 1) % p in seen
        if hit:
            mask |= 1 << i
        else:
            mask &= ~(1 << i)
    return 1 << p, mask & INITIAL


@cache
def permitted(tag):
    return sum(1 << i for i, a in enumerate(TARGETS) if tag.bit_length() - 1 not in a)


@cache
def options(js):
    return sorted({option(x, p) for pair in combinations(js, 2)
                   for x, p in PAIRS[pair] if p not in COMMON})


def applies(state, missing, used, live):
    a, u, w = state
    return a & missing == a and u & used == u and live & w == live


def generate():
    pool = [[] for _ in range(6)]
    choices = [[] for _ in range(6)]

    def visit(n, missing, used, live):
        if n == 0:
            assert missing
            return missing & -missing, 0, ALL
        for state in pool[n]:
            if applies(state, missing, used, live):
                return state
        js = [j for j in PRIORITY if missing >> j & 1]
        if len(js) <= n:
            js = [j for j in range(3, 51) if missing >> j & 1
                  and not (j == 30 and missing >> 6 & 1)]
        js = tuple(js[:n+1])
        assert len(js) == n+1
        # Retain just the obligations used by at least one branch.
        a, u, w = sum(1 << j for j in js), 0, ALL
        for tag, hits in options(js):
            if used & tag:
                u |= tag
                continue
            if not live & permitted(tag):
                w &= ~permitted(tag)
                continue
            if n == 1 and a & ~hits:
                continue
            c, d, e = visit(n-1, missing & ~hits, used | tag, live & permitted(tag))
            a |= c
            u |= d & ~tag
            w &= e | ~permitted(tag)
        state = a, u, w
        assert applies(state, missing, used, live)
        choices[n].append(js)
        pool[n].append(state)
        return state

    start = visit(5, INITIAL, 0, ALL)
    print("Initial state", start)
    print("Layer sizes", [len(layer) for layer in pool[1:]])
    keys = list(PAIRS)
    needs, plans = {}, []
    for n in range(1, 6):
        for js, (a, u, w) in zip(choices[n], pool[n]):
            branches = []
            for key in combinations(js, 2):
                word = 0
                for pos, (x, p) in enumerate(PAIRS[key]):
                    if p in COMMON:
                        continue
                    tag, hits = option(x, p)
                    live = w & permitted(tag)
                    if u & tag or not live:
                        continue
                    if n == 1:
                        v = a & ~hits
                        assert v
                        c, ref = v & -v, 0
                    else:
                        ref = next(i for i, state in enumerate(pool[n-1])
                                   if applies(state, a & ~hits, u | tag, live))
                        c = pool[n-1][ref][0]
                    needs[x, p] = needs.get((x, p), 0) | c
                    assert ref < 4096
                    word |= ref << (12 * pos)
                branches.extend([keys.index(key), word])
            plans.append(" ".join(map(str, [n, a, u, w, *js, *branches])))
    masks = [";".join(" ".join(str(j) for j in CODES if needs.get(s, 0) >> j & 1)
                      for s in PAIRS[key]) for key in keys]
    return {"misses.txt": masks, "plans.txt": plans}


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("Enable assertions")
    for name, rows in generate().items():
        path = HERE / name
        data = ("\n".join(rows) + "\n").encode()
        if args.write:
            path.write_bytes(data)
        elif path.read_bytes().replace(b"\r\n", b"\n") != data:
            raise SystemExit(f"Certificate mismatch in {name}")
        print(name, len(data), "bytes")
