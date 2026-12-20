"""Generate the complete exclusion between 4^18 and 4^19 except for one term."""
import argparse

from generate_listed import LIMIT, ROOT, render_interval

TERM = 212973348315


def source():
    # Keep the strict threshold for the new power. The first 467
    # integers can only use the earlier 17 powers in the sieve.
    start = 4**18 + 1
    mid = start + LIMIT
    stop = 4**19 + 1
    return "\n".join([
        "import ListedCover",
        "namespace FourthExtension",
        "open Sieve PowerCover PowerRelations Listed",
        "set_option maxRecDepth 16384",
        "set_option maxHeartbeats 0",
        "set_option Elab.async false",
        f"def terms : List Nat := [{TERM}]",
        render_interval(4, 17, {TERM}, start, mid),
        render_interval(4, 18, {TERM}, mid, stop),
        "theorem only : Band 4 (4^18+1) (4^19+1) terms :=",
        "  Listed.join Band17.complete Band18.complete",
        "#print axioms only",
        "end FourthExtension", ""])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    path = ROOT / "Base4To19.lean"
    data = source().encode()
    if args.check:
        if data != path.read_bytes():
            raise SystemExit(f"certificate differs: {path.name}")
    else:
        path.write_bytes(data)
    print(f"{path.name}: {len(data)} bytes")
