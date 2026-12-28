"""Replay the strengthened lower bound using only the Python standard library."""
from pathlib import Path
from lower_six import check
from crt import check_indices, check_special

HERE = Path(__file__).resolve().parent


def refute(edges, budget):
    vertices = sorted(set().union(*edges))
    rows = [sum(1 << vertices.index(p) for p in e) for e in edges]
    cols = [sum(1 << r for r, m in enumerate(rows) if m >> i & 1)
            for i in range(len(vertices))]
    nodes = 0

    def visit(todo, left, allowed, levels):
        # levels[k] marks rows with k allowed vertices, restricted to todo.
        nonlocal nodes
        nodes += 1
        while True:
            assert todo, "short transversal"
            if not left or todo & levels[0]:
                return
            units = todo & levels[1]
            if not units:
                break
            only = rows[(units & -units).bit_length()-1] & allowed
            assert only.bit_count() == 1
            todo &= ~cols[only.bit_length()-1]
            left -= 1

        # Pack pairwise disjoint residual edges, shortest first.
        pool = todo
        size = 2
        for _ in range(left):
            if not pool:
                break
            while not pool & levels[size]:
                size += 1
            group = pool & levels[size]
            edge = rows[(group & -group).bit_length()-1] & allowed
            assert edge.bit_count() == size
            while edge:
                bit = edge & -edge
                pool &= ~cols[bit.bit_length()-1]
                edge -= bit
        if pool:
            return

        i = max(range(len(cols)), key=lambda i:
                (cols[i] & todo).bit_count() if allowed >> i & 1 else -1)
        c = cols[i]
        assert c & todo and allowed >> i & 1
        rest = allowed ^ (1 << i)
        visit(todo & ~c, left-1, rest, levels)
        shifted = [(a & ~c) | (b & c) for a, b in zip(levels, levels[1:]+[0])]
        visit(todo, left, rest, shifted)

    assert all(1 <= len(e) <= 6 for e in edges)
    levels = [sum(1 << i for i, e in enumerate(edges) if len(e) == j)
              for j in range(7)]
    visit((1 << len(edges))-1, budget, (1 << len(cols))-1, levels)
    print(len(edges), "edges on", len(vertices), "primes", nodes, "nodes")
    print("Lower bound", budget+1)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    check_indices()
    edges = [check(l) for name in ("witnesses.txt", "extended.txt")
             for l in (HERE / name).read_text().splitlines()]
    edges += [check_special(l) for l in (HERE / "residues.txt").read_text().splitlines()]
    refute(edges, 21)
