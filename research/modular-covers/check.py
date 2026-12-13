from itertools import combinations
from math import lcm, prod
from functools import cache
P=(3,5,7,11,13,17,19)
@cache
def witness(p,a):
    # Positive powers form a cycle, including a singleton if a=0.
    orbit=[a]
    while (nxt:=orbit[-1]*a%p)!=a:
        orbit.append(nxt)
    # Earliest exponent giving the target for each phase, or zero if absent.
    return [orbit.index(y)+1 if y in orbit else 0 for x in orbit for y in [(x+1)%p]]
def passes(b,ps):
    arrays=[witness(p,b%p) for p in ps]
    d=max(map(len,arrays)); L=lcm(*map(len,arrays))
    return all(any(0<(k:=xs[(j-1)%len(xs)])<j for xs in arrays) for j in range(2,d+L+1))
def pair(b):
    return b%15 in (2,8) or b%35 in (3,12,17,33)
if __name__=='__main__':
 for ps in combinations(P,3):
    if max(ps)<13: continue
    m=prod(ps); M=lcm(m,105)
    residues=[b for b in range(m) if passes(b,ps)]
    genuine=[b for b in range(M) if b%m in residues and not pair(b)]
    if genuine:
        print(ps,m,len(residues),M,len(genuine),genuine[:16])
