"""Verify the unique minimum transversal on the enlarged witness family."""
from ast import literal_eval

from check_ten import HERE, check_cover, can_hit
from lower import witness_rows
from universal_ten import TARGET


def main():
    edges = []
    for name in ("strengthened.txt", "additional.txt", "uniqueness.txt"):
        for b, primes, indices in witness_rows(HERE / name):
            edge = frozenset(primes)
            check_cover(b, edge, set(indices))
            assert TARGET & edge
            edges.append(edge)
    assert len(set(edges)) == len(edges) == 145
    lean = (HERE / "FiveUnique.lean").read_text(encoding="utf8")

    def data(name):
        return literal_eval(lean.split(f"def {name} : ", 1)[1].split(":= ", 1)[1].split("\n\n", 1)[0].split("\ndef ", 1)[0])

    assert data("support") == sorted(set().union(*edges))
    assert data("target") == sorted(TARGET)
    assert data("edges") == [sorted(e) for e in edges]
    print("Verified 145 distinct genuine five-prime covers")
    for p in sorted(TARGET):
        # A transversal omitting p would also hit every reduced edge.
        assert not can_hit([edge - {p} for edge in edges], 10), p
    print("Only transversal of size at most ten:", sorted(TARGET))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions to check the certificates")
    main()
