"""Reproduce joint.txt. Lean checks every identity before using its bound."""
from itertools import combinations, product
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "five-covers"))
from generate_five import identity, polynomial, prime_divisors


def generate():
    pairs = set()
    for name in ("witnesses.txt", "extended.txt", "additional.txt"):
        for line in (HERE / name).read_text().splitlines():
            b, *data = map(int, line.split())
            if 2 in data[6:] and any(p > 7 and (b*b-b+1) % p == 0 for p in data[:6]):
                pairs.update(combinations(data[6:], 2))
    primes = set()
    out = []
    for j, h in sorted(pairs):
        row = []
        for k, t in product(range(1, j), range(1, h)):
            c, u, v = identity(polynomial(j, k), polynomial(h, t))
            primes.update(prime_divisors(c))
            row.append(' '.join(map(str, u)) + ':' + ' '.join(map(str, v)))
        out.append(f'{j} {h};' + ';'.join(row))
    yield ' '.join(map(str, sorted(primes)))
    yield from out


if __name__ == "__main__":
    data = ('\n'.join(generate()) + '\n').encode()
    if sys.argv[1:] == ['--write']:
        (HERE / 'joint.txt').write_bytes(data)
    elif (HERE / 'joint.txt').read_bytes().replace(b'\r\n', b'\n') != data:
        raise SystemExit("Certificate mismatch")
    print("Verified joint.txt", len(data), "bytes")
