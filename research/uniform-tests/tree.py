"""First-miss implementation of the uniform tree, through three slots."""
from functools import cache
from itertools import product
from math import comb, lcm
from pathlib import Path
import sys

root = Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).resolve().parents[1]
sys.path.insert(0, str(root/'five-covers'))
from upper import polynomial, prime_divisors, resultant, common_roots


def divide(f, g):
    # Monic divisor, coefficients in increasing order.
    a = list(f)
    q = [0] * max(0,len(a)-len(g)+1)
    for t in reversed(range(len(q))):
        q[t] = a.pop()
        for i,c in enumerate(g[:-1]):
            a[i+t] -= q[t]*c
    return tuple(q), tuple(a)


@cache
def factors(f):
    for d in range(1,(len(f)-1)//2+1):
        # All complex roots have modulus at most two.
        bounds = [comb(d,i)*2**(d-i) for i in range(1,d)]
        for a in product((-1,1), *(range(-v,v+1) for v in bounds)):
            g = a+(1,)
            q,r = divide(f,g)
            if not any(r):
                return factors(g) | factors(q)
    return {f}


@cache
def next_slots(s,j):
    out = set()
    for k in range(1,j):
        f = polynomial(j,k)
        if not s:
            out.update((0,j,*g) for g in factors(tuple(f)))
            continue
        g = list(s[2:])
        r = resultant(f,g)
        assert r
        for p in prime_divisors(r):
            for x in common_roots(f,g,p):
                out.add((p,x))
    return out


@cache
def cycle(s):
    if not s:
        return 1
    if s[0]:
        return s[0]-1
    n = 3*s[1]
    return n if not any(divide((-1,)+(0,)*(n-1)+(1,),s[2:])[1]) else 0


@cache
def symbolic(s,j):
    return any(not any(divide(polynomial(j,k),s[2:])[1]) for k in range(1,j))


def miss(state):
    fixed = [
        (s[0],s[1],set()) for s in state if s and s[0]]
    polys = [s for s in state if s and not s[0]]
    ds = [cycle(s) for s in state if cycle(s)]
    end = max([1]+ds)+lcm(*ds)
    full = True
    j = 1
    while True:
        hit = False
        for p,x,seen in fixed:
            y = pow(x,j,p)
            hit |= (y+1)%p in seen
            seen.add(y)
        if j>=2 and not hit:
            hit = any(cycle(s) and symbolic(s,j) for s in polys)
            if not hit:
                if not any(not cycle(s) and symbolic(s,j) for s in polys):
                    return j
                if j>max([1]+ds):
                    full = False
        if j==end and full:
            return None
        j += 1


def run(m):
    visited = set()
    queries = set()
    primes = set()
    maxfree = 0

    def visit(state):
        nonlocal maxfree
        if state in visited:
            return
        visited.add(state)
        j = miss(state)
        if j is None:
            return
        queries.add(j)
        for s in set(state):
            if s and s[0]:
                continue
            if not s:
                maxfree = max(j,maxfree)
            rest = list(state)
            rest.remove(s)
            for t in next_slots(s,j):
                if t[0]:
                    primes.add(t[0])
                    if any(u and u[0]==t[0] and u!=t for u in rest):
                        continue
                visit(tuple(sorted(rest+[t])))

    visit(((),)*m)
    assert (len(visited),maxfree,max(queries),max(primes,default=0)) == {
        1:(2,2,3,0), 2:(14,3,6,7), 3:(1818,6,4125,131479)}[m]
    if m == 3:
        assert queries == {2,3,4,5,6,7,9,11,13,15,18,21,27,30,33,39,
                           42,45,51,63,78,87,99,165,429,4125}
    print('First failures',sorted(queries))
    print('Slots',m,'states',len(visited),'last free query',maxfree,
          'sharp endpoint',max(queries),'largest fixed prime',max(primes,default=0))


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    for m in (1,2,3):
        run(m)
