"""Generate the three post-bridge certificates using fixed-width blocks."""
from dataclasses import dataclass
from pathlib import Path

from generate import code
from segments import M, WIDTH, sieve, tiled


@dataclass(frozen=True)
class Band:
    q: int
    m: int
    lo: int
    hi: int
    k: int

    @property
    def first(self):
        return self.lo // self.m + 1

    @property
    def stop(self):
        return self.hi // self.m + 1

    def blocks(self):
        for a in range(self.first, self.stop, WIDTH):
            yield a, min(self.stop, a + WIDTH)


BANDS = (
    Band(53, M * 53, 2**52 + 53, 2**58 + 59, 51),
    Band(59, M * 53 * 59, 2**58 + 59, 2**60 + 61, 57),
    Band(61, M * 53 * 59 * 61, 2**60 + 61, 2**64, 59),
)


def block_prefixes(filters, blocks):
    """Count how many filters are needed to empty each block."""
    patterns = [(p, tiled(p, z, d)) for p, z, d in filters]
    prefixes = []
    for a, b in blocks:
        live = (1 << (b - a)) - 1
        for count, (p, mask) in enumerate(patterns, 1):
            live &= mask >> (a % p)
            if not live:
                prefixes.append(count)
                break
        else:
            raise ValueError(f"block [{a}, {b}) has survivors")
    return prefixes


def select_rows(band):
    """Retain only effective rows, strongest residue density first."""
    return [row for row, _ in sieve(band.m, band.k, band.first, band.stop)]


def generate(band, filters):
    q = band.q
    yield """import Segment
namespace Sieve
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
"""
    yield f"""theorem dvd{q} {{n : Nat}} (h : Clear n) (lo : 2^({q}-1)+{q} < n) : {q} ∣ n :=
  force (p:={q}) (K:={q}-1) (code:={code(1, q, q-1)}) h (by decide) lo (by decide +kernel)
"""
    yield from generate_cover(band, filters, q)
    yield "end Sieve\n"


def generate_cover(band, filters, q):
    """Emit the filter checks and the joined cover under the given suffix."""
    yield f"def filters{q} : List Row := ["
    yield ",\n".join(f"  ⟨{p}, {z}, {pow(band.m, -1, p)}, {d}⟩"
                     for p, z, d in filters) + "]\n"
    yield f"""theorem valid{q} : filters{q}.all (valid {band.m} {band.k} {band.first} {WIDTH}) := by
  decide +kernel
"""
    names = []
    blocks = list(band.blocks())
    counts = block_prefixes(filters, blocks)
    full = (band.stop - band.first) // WIDTH
    for j in range(0, full, 8):
        group = counts[j:min(j+8, full)]
        a = blocks[j][0]
        b = blocks[j+len(group)-1][1]
        name = f"part{q}_{j}"
        names.append(name)
        yield f"""private theorem {name} : Covered {band.m} {a} {b} :=
  batchCover valid{q} {a} {group} (by decide) (by decide +kernel)
"""
    if full < len(blocks):
        a, b = blocks[-1]
        names.append(f"tail{q}")
        yield f"""private theorem tail{q} : Covered {band.m} {a} {b} :=
  segmentPrefix valid{q} {counts[-1]} {a} {b} (by decide) (by decide) (by decide +kernel)
"""
    while len(names) > 1:
        pairs = zip(names[::2], names[1::2])
        names = [f"(join {left} {right})" for left, right in pairs] + names[len(names)//2*2:]
    yield f"""theorem cover{q} : Covered {band.m} {band.first} {band.stop} :=
  {names[0]}
"""


if __name__ == "__main__":
    for band in BANDS:
        filters = select_rows(band)
        Path(f"Certificate{band.q}.lean").write_bytes(
            "\n".join(generate(band, filters)).encode("utf8"))
        print(band.q, band.m, band.first, band.stop, band.k,
              divmod(band.stop - band.first, WIDTH), len(filters), filters[-1][0])
