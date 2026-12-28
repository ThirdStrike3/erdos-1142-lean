"""Independent finite expansion. No use of the prime replacement lemma."""
from math import isqrt, prod, gcd
from pathlib import Path
from itertools import combinations
import sys

def prime(n):
    return n >= 2 and all(n%d for d in range(2,isqrt(n)+1))

def hits(x,p):
    powers = [pow(x,i,p) for i in range(1,p)]
    assert len(set(powers)) == p-1 or x % p
    return powers

def verify(b,ps,js):
    assert min(ps)>2 and len(ps)==len(js)==6 and min(js)>=2
    assert all(prime(p) and b%p for p in ps)
    assert b*b-b+1 > max(ps)
    groups = [[b**j+1-b**k for k in range(1,j)] for j in js]
    for a,c in combinations(groups,2):
        if gcd(prod(a),prod(c))!=1:return False
    periods = {p:hits(b,p) for p in ps}
    primitive = [p for p,w in periods.items() if len(set(w))==p-1]
    assert any(((p-1)//2-(q-1)//2)%gcd(p-1,q-1) for p,q in combinations(primitive,2))
    for j in range(2,max(ps)+1):
        assert any((w[(j-1)%(p-1)]+1)%p in w[:j-1] for p,w in periods.items())
    return True

def expand(path,limit):
    # Distinct new primes per row, all larger than every original prime.
    roots = []
    for p in range(211,2000,6):
        if prime(p):
            x=next(x for x in range(2,p) if (x*x-x+1)%p==0)
            roots.append((p,x))
    edges=[]
    for line in path.read_text().splitlines():
        b,*row=map(int,line.split())
        core={p for p in row[:6] if (b*b-b+1)%p}
        js=set(row[6:])
        assert len(core)==5 and max(core)<211
        h=prod(core)
        for p in range(2,44):
            if prime(p) and p not in core:h*=p
        count=0
        for q,x in roots:
            a=b%prod(core)
            a+=prod(core)*(-a*pow(prod(core),-1,h//prod(core))%(h//prod(core)))
            a+=h*((x-a)*pow(h,-1,q)%q)
            if verify(a,core|{q},js):
                count+=1
                if count>limit:break
        assert count>limit
        edges.append(core)
    print(len(edges)*(limit+1),'explicit genuine covers',flush=True)
    return edges

def refute(edges,k):
    # For a chosen missing edge every solution selects at least one of its
    # vertices. Test disjoint branches according to the first selected one.
    vertices=sorted(set().union(*edges))
    masks=[sum(1<<vertices.index(p) for p in e) for e in edges]
    columns={1<<i:sum(1<<j for j,e in enumerate(masks) if e>>i&1)
             for i in range(len(vertices))}
    calls=0
    def recurse(todo,allowed,left):
        nonlocal calls
        calls+=1
        assert todo
        if left==0:return
        # Greedy packing, starting each time with the first remaining edge.
        pool=todo
        best=None
        for _ in range(left):
            if not pool:break
            e=masks[(pool&-pool).bit_length()-1]&allowed
            if not e:return
            if best is None or e.bit_count()<best.bit_count():best=e
            while e:
                bit=e&-e
                pool &= ~columns[bit]
                e-=bit
        if pool:return
        options=[]
        while best:
            b=best&-best
            options.append(((columns[b]&todo).bit_count(),b))
            best-=b
        for _,b in sorted(options,reverse=True):
            allowed-=b
            recurse(todo&~columns[b],allowed,left-1)
    recurse((1<<len(edges))-1,(1<<len(vertices))-1,k)
    print('No transversal of size',k,'or less.',calls,'nodes')

if __name__=='__main__':
    if not __debug__:raise RuntimeError("Enable assertions")
    limit=int(sys.argv[1])
    refute(expand(Path(__file__).with_name('witnesses.txt'),limit),limit)
