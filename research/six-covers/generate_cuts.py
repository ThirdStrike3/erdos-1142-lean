"""Generate a packed search proof from the witness rows. Standard library only."""
from argparse import ArgumentParser
from collections import Counter
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
LIMIT = 24000
sys.set_int_max_str_digits(0) if hasattr(sys, "set_int_max_str_digits") else None


def edges():
    for f in ("witnesses", "extended", "additional"):
        for line in (HERE / (f + ".txt")).read_text().splitlines():
            b, *row = map(int, line.split())
            ps = row[:6]
            if 2 in row[6:]:
                for p in ps:
                    if p > 7 and (b*b-b+1) % p == 0:
                        ps.remove(p)
                        break
            yield ps
    for line in (HERE / "residues.txt").read_text().splitlines():
        yield list(map(int, line.split()))[::2]


def certificate():
    es = list(edges())
    vs = sorted(set().union(*es))
    assert len(es) == 1809 and len(vs) == 57 and max(vs) < 1152
    rows = [sum(1 << vs.index(p) for p in e) for e in es]
    cols = [sum(1 << j for j, r in enumerate(rows) if r >> i & 1) for i in range(len(vs))]
    levels = [sum(1 << j for j, r in enumerate(es) if len(r) == k) for k in range(7)]
    groups = []
    stats = Counter()

    # Code is (integer, bit length, first layer eligible to use it).
    def store(z, code):
        val, size, rank = code
        if rank == len(groups):
            groups.append([])
        index = len(groups[rank])
        assert index < 65536 and rank < 256
        groups[rank].append((*z, val))
        return 2 | (index << 2) | (rank << 18), 26, rank+1

    def leaf(todo, k, allowed, levels):
        if not todo:
            stats["listed"] += 1
            return 3, 2, 0
        pool, size, word = todo, 0, 0
        for r in range(k+1):
            if not pool:
                return None
            while not pool & levels[size]:
                size += 1
            group = pool & levels[size]
            j = (group & -group).bit_length()-1
            word |= j << (2+11*r)
            edge = rows[j] & allowed
            assert edge.bit_count() == size
            if not edge:
                break
            while edge:
                bit = edge & -edge
                pool &= ~cols[bit.bit_length()-1]
                edge -= bit
        stats["packed"] += 1
        stats["digits"] += r+1
        return word, 2+11*(r+1), 0

    def visit(todo, k, yes, no, allowed, levels):
        end = leaf(todo, k, allowed, levels)
        if end is not None:
            return end
        units = todo & levels[1]
        if units:
            i = (rows[(units & -units).bit_length()-1] & allowed).bit_length()-1
        else:
            i = max(range(len(vs)), key=lambda x:
                    (cols[x] & todo).bit_count() if allowed >> x & 1 else -1)
        stats["split"] += 1
        p, col = vs[i], cols[i]
        bit = 1 << p
        rest = allowed ^ (1 << i)
        assert todo & col and not (yes | no) & bit
        left = visit(todo & ~col, k-1, yes | bit, no, rest, levels)
        shifted = [(a & ~col) | (b & col) for a, b in zip(levels, levels[1:]+[0])]
        right = visit(todo, k, yes, no | bit, rest, shifted)
        if left[1]+right[1]+29 > LIMIT:
            if left[1] > right[1]:
                left = store((k-1, yes | bit, no), left)
            else:
                right = store((k, yes, no | bit), right)
        a, s, g = left
        b, t, h = right
        assert s < 65536
        word = 1 | (p << 2) | (s << 13) | (a << 29) | (b << (29+s))
        return word, 29+s+t, max(g, h)

    root = visit((1 << len(es))-1, 22, 0, 0, (1 << len(vs))-1, levels)
    store((22, 0, 0), root)
    print(stats, [len(layer) for layer in groups])
    return groups


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("Enable assertions")
    layers = certificate()
    path = HERE / "cuts.txt"
    data = "".join(f"{i} {k} {y} {n} {z}\n" for i, layer in enumerate(layers)
                   for k, y, n, z in layer).encode()
    print(len(data), "bytes")
    if args.write:
        path.write_bytes(data)
    elif path.read_bytes().replace(b"\r\n", b"\n") != data:
        raise SystemExit("Certificate mismatch")
