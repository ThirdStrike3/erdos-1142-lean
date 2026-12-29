"""Generate checked joint-root data for the six-prime upper bound."""
from itertools import product
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / 'five-covers'))
from generate_five import identity, polynomial, prime_divisors
from upper import common_roots

pairs = [(3, 4), (3, 5), (3, 6), (3, 7), (3, 9), (3, 11), (3, 12), (3, 13), (3, 15), (3, 17), (3, 18), (3, 19), (3, 21), (3, 23), (3, 24), (3, 25), (3, 27), (3, 29), (3, 30), (3, 31), (3, 33), (4, 5), (4, 6), (4, 7), (4, 9), (4, 11), (4, 12), (4, 13), (4, 15), (4, 17), (4, 18), (4, 19), (4, 21), (4, 23), (4, 24), (4, 25), (4, 29), (4, 31), (4, 33), (5, 6), (5, 7), (5, 9), (5, 11), (5, 12), (5, 13), (5, 15), (5, 17), (5, 18), (5, 19), (5, 21), (5, 23), (5, 25), (5, 27), (5, 29), (6, 7), (6, 9), (6, 11), (6, 12), (6, 13), (6, 15), (6, 17), (6, 18), (6, 19), (6, 21), (6, 23), (6, 25), (6, 27), (6, 29), (6, 33), (6, 36), (7, 9), (7, 11), (7, 12), (7, 13), (7, 15), (7, 17), (7, 18), (7, 19), (7, 21), (7, 23), (7, 25), (7, 27), (7, 29), (7, 31), (7, 33), (9, 11), (9, 12), (9, 13), (9, 15), (9, 17), (9, 18), (9, 19), (9, 21), (9, 23), (9, 25), (11, 12), (11, 15), (11, 17), (11, 18), (11, 19), (11, 21), (12, 13), (12, 15), (12, 17), (13, 17), (13, 19), (15, 17), (15, 18), (15, 19), (17, 18), (17, 19), (17, 21), (17, 23), (18, 19), (19, 21)]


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
    p = HERE/'six-joint.txt'
    if sys.argv[1:] == ['--write']:
        p.write_bytes(data)
    elif p.read_bytes().replace(b'\r\n',b'\n') != data:
        raise SystemExit('Certificate mismatch')
    print(len(data),'bytes')
