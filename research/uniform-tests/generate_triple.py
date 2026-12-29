"""Generate checked joint-root data for the three-prime upper bound."""
from itertools import product
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / 'five-covers'))
from generate_five import identity, polynomial, prime_divisors
from upper import common_roots

pairs = [(3,4),(3,5),(3,6),(3,7),(3,9),(3,15),(3,33),(4,5),
         (4,9),(4,15),(4,33),(5,7),(5,9),(6,18)]


def generate():
    for j,h in pairs:
        primes, roots, certs = set(), set(), []
        for k,t in product(range(1,j),range(1,h)):
            f,g = polynomial(j,k),polynomial(h,t)
            c,u,v = identity(f,g)
            for p in prime_divisors(c):
                primes.add(p)
                roots.update((x,p) for x in common_roots(f,g,p))
            certs.append(' '.join(map(str,u))+':'+' '.join(map(str,v)))
        yield ';'.join([f'{j} {h}', ' '.join(map(str,sorted(primes))),
                        ' '.join(f'{x} {p}' for x,p in sorted(roots)), *certs])


if __name__ == '__main__':
    data = ('\n'.join(generate())+'\n').encode()
    p = HERE/'triple-joint.txt'
    if sys.argv[1:] == ['--write']:
        p.write_bytes(data)
    elif p.read_bytes().replace(b'\r\n',b'\n') != data:
        raise SystemExit('Certificate mismatch')
    print(len(data),'bytes')
