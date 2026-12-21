"""Independent arithmetic spot checks on the manuscript. Python 3.10+, no packages."""
from fractions import Fraction
from itertools import combinations, product
from math import prod, lcm
from pathlib import Path
import csv

if not __debug__:
    raise RuntimeError("Enable assertions")
def poly(j,k):
    a=[Fraction(0)]*(j+1)
    a[0]=a[j]=Fraction(1)
    a[k]-=1
    return a

def resultant(f,g):
    # Absolute resultant via polynomial remainders over Q (not a Sylvester matrix).
    val=Fraction(1)
    while len(g)>1:
        m,n=len(f)-1,len(g)-1
        r=f[:]
        while len(r)>n:
            a=r[-1]/g[-1]
            for i in range(1,n+2):
                r[-i]-=a*g[-i]
            while r and not r[-1]:
                r.pop()
        assert r
        val*=abs(g[-1])**(m-len(r)+1)
        f,g=g,r
    val*=abs(g[0])**(len(f)-1)
    assert val.denominator==1
    return int(val)

def factors(a):
    p=2
    while p*p<=a:
        if a%p==0:
            yield p
            while a%p==0:
                a//=p
        p+=1
    if a>1: yield a

def joint(u,v):
    return {p for i,j in product(range(1,u),range(1,v))
            for p in factors(resultant(poly(u,i),poly(v,j)))}
for j,expected in [(4,[[1,1,5],[5,1,1]]),(5,[[1,5,1,8],[8,1,5,1]])]:
    assert [[resultant(poly(3,i),poly(j,k)) for k in range(1,j)] for i in (1,2)]==expected
for u,v in [(2,3),(2,4),(2,5),(2,6),(2,9),(3,4),(3,5),(3,6),(4,5)]:
    assert joint(u,v)-{2,3,5,7}=={(3,6):{17,19},(4,5):{17}}.get((u,v),set())
print("Pair and anchor resultants matched")
def hit(a,p,j):
    return any((pow(a,j,p)+1-pow(a,k,p))%p==0 for k in range(1,j))
J={3,5,7,9,11,15}
Q=set().union(*(joint(*pair) for pair in combinations(sorted(J),2)))-{2,3,5,7,17}
assert (len(Q),max(Q))==(90,5801)
S={(p,frozenset(j for j in J if hit(a,p,j))) for p in Q for a in range(p)}
S=[(p,A) for p,A in S if len(A)>=2]
assert len(S)==167 and max(len(A) for p,A in S)<=4
assert all(A|B!=J for (p,A),(q,B) in combinations(S,2) if p!=q)
print("Universal-set obstruction: 90 primes, 167 labelled subsets")
def orbit(b,p):
    x=b%p
    a=[]
    while x not in a:
        a.append(x)
        x=x*b%p
    assert x==a[0]
    return a
def covered(b,P):
    cycles=[(p,orbit(b,p)) for p in P]
    ds=[len(a) for p,a in cycles]
    for j in range(2,max(ds)+lcm(*ds)+1):
        if b**min(j-1,3)*(b-1)+1<=max(P):
            if not any(1<p<b**j+1-b**k and (b**j+1-b**k)%p==0 for p in P for k in range(1,j)):
                return False
            continue
        if not any((a[(j-1)%len(a)]+1)%p in a[:j-1] for p,a in cycles):
            return False
    return True
def paired(b):
    return b%15 in (2,8) or b%35 in (3,12,17,33)
rows=[(266,{3,17,23}),(57,{5,11,31}),(89,{7,13,19}),
      (66,{7,23,29}),(1304,{3,17,41}),(127,{5,13,19})]
for b,P in rows:
    assert covered(b,P) and not paired(b)
tests=[{5,7,41},{3,7,13},{3,5,23},{3,5,13},{5,7,23},{3,7,11}]
for i,t in enumerate(tests):
    assert [j for j,(_,P) in enumerate(rows) if not t&P]==[i]
assert sorted(t for t in combinations(sorted(set.union(*(P for b,P in rows))),3)
              if all(set(t)&P for b,P in rows))==[(3,5,7),(5,7,17)]
print("All six genuine examples, deletion controls and both minimum transversals matched")
with Path(__file__).with_name("finite-7-without-5.csv").open() as f:
    table=[tuple(map(int,row)) for row in list(csv.reader(f))[1:]]
assert len(set(table))==len(table)==64
for p,q,r,m,b in table:
    assert b<m and m==p*q*r and covered(b,(p,q,r))
    assert any(not paired(b+i*m) for i in range(15))
print("All 64 finite rows admit the required witnesses and a genuine lift")
for P,expected in [((3,17,23),[62,248,266,269,386,473,860,998]),((3,17,41),[197,743,1304,1727])]:
    assert [b for b in range(prod(P)) if covered(b+prod(P),P)]==expected
print("Both tables avoiding 5 and 7 matched")
for q in (13,19,31,37,43,61,67,73,79,97):
    a=next(x for x in range(q) if (x*x-x+1)%q==0)
    P=(5,11,q)
    L=prod(p for p in range(2,q) if p not in (5,11) and list(factors(p))==[p])
    b=L*((2+55*((a-2)*pow(55,-1,q)%q))*pow(L,-1,55*q)%(55*q))
    assert covered(b,P) and not paired(b)
    assert not any((b*b-b+1)%p==0 for p in range(2,q))
print("Ten instances of the order-six construction passed")

assert covered(12725,(3,11,13,17))
assert not paired(12725)
print("b=12725: {3,11,13,17} covers, avoiding 5 and 7")
compressed={(11,17):([3,4],[10,12]), (17,23):([11,14],[13,15,16,20]),
   (17,47):([10,12],[6,8]), (17,61):([10,12],[26,54]),
   (17,73):([10,12],[52,66]), (17,103):([10,12],[10,31]),
   (23,29):([15,20],[8,11])}
assert set(table)=={(7,q,r,7*q*r,b) for (q,r),(Q,R) in compressed.items()
  for b in range(7*q*r) if b%7 in (3,5) and b%q in Q and b%r in R}
print("The compressed CRT table agrees exactly with all 64 rows")
