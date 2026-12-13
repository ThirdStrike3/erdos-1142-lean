"""Exact finite certificate for the non-parametric part of the classification."""
from csv import writer
from functools import cache
from itertools import combinations, product
from math import gcd, lcm, prod
from pathlib import Path

from check_optimal_sets import polynomial, prime_factors, resultant
from check_five_branch import table


def hit(p, a, j):
    return any((pow(a,j,p)+1-pow(a,k,p))%p==0 for k in range(1,j))


@cache
def joint(j,h):
    """All odd primes other than 5 and 7 and residues witnessing both exponents."""
    allowed=set()
    for k,l in product(range(1,j),range(1,h)):
        allowed.update(prime_factors(abs(resultant(polynomial(j,k),polynomial(h,l)))))
    return {p: tuple(r for r in range(p) if hit(p,r,j) and hit(p,r,h))
            for p in sorted(allowed-{2,5,7})}


def crt(entries):
    b,m=0,1
    for p,r in entries:
        b += ((r-b)*pow(m,-1,p)%p)*m
        m *= p
    return b


@cache
def orbit(p,a):
    values=[a]
    while (nxt:=values[-1]*a%p)!=a:
        values.append(nxt)
    first={r:i for i,r in enumerate(values,1)}
    return [first.get((r+1)%p,0) for r in values]


def screened(b,ps):
    # A small direct check avoids building unnecessary long orbits.
    if any(not any(hit(p,b,j) for p in ps) for j in range(2,40)):
        return False
    ws=[orbit(p,b%p) for p in ps]
    ds=list(map(len,ws))
    for j in range(2,max(ds)+1):
        if not any(0<w[(j-1)%len(w)]<j for w in ws):
            return False
    bad_phases=[[j%len(w) for j,k in enumerate(w,1) if k==0] for w in ws]
    # After the prefix, the CRT is compatible exactly when a common
    # missing exponent class exists. Such a class recurs without bound.
    return not any(all((a-b)%gcd(m,n)==0 for (a,m),(b,n) in combinations(zip(rs,ds),2))
                   for rs in product(*bad_phases))


def investigate7(samples, residues7):
    out={}
    for r in residues7:
        for entries in samples:
            qs=tuple(sorted((7,*(p for p,a in entries))))
            b=crt(((7,r),*entries))
            if screened(b,qs):
                out.setdefault(qs,set()).add(b)
    return out


def verify_structure():
    aux_candidates, aux = table()
    assert len(aux_candidates) == 24 and max(aux_candidates)==829
    assert aux=={7:[2,4],11:[2,6,7,8],17:[10,12],19:[2,3,10,13,14,15],
                 23:[17,19],73:[18,36,41,57,69,71]}
    for b in (2,3,4):
        assert b*b-b+1 in (3,7,13)

    # Odd prime 5 hits no exponent on the nonprimitive residues.
    assert all(not hit(5,a,j) for a in (0,1,4) for j in range(2,10))
    # A root of X^2-X+1 at a prime greater than 7 can supply
    # only phases 2 and 4 modulo 6. Prove via resultants.
    for j,k in product((0,1,3,5),range(1,7)):
        assert prime_factors(abs(resultant(polynomial(2,1),
               [(1 if i==0 else 0)+(1 if i==j else 0)-(1 if i==k else 0)
                for i in range(max(j,k)+1)]))) <= {2,3,7}

    for a in (0, 1, 6):
        assert all(not hit(7, a, j) for j in range(2, 14))
    for a in (2, 4):
        assert all(hit(7, a, j) == (j % 3 == 0) for j in range(2, 14))
    for a in (3, 5):
        assert all(hit(7, a, j) == (j != 4 and j % 6 != 3)
                   for j in range(2, 14))

    early45=joint(4,5)
    assert {p:v for p,v in early45.items() if v}=={17:(11,14)}
    assert all(not hit(17,a,11) for a in (11,14))

    J=(3,4,9,15)
    signatures={}
    for j,h in combinations(J,2):
        for p,rs in joint(j,h).items():
            for a in rs:
                signatures[(p,a)]={e for e in J if hit(p,a,e)}
    three={(p,a) for (p,a),v in signatures.items() if len(v)>=3}
    assert three=={(13,2),(13,6),(13,7),(13,11),(23,15),(23,20),(47,6),(47,8)}

    for b in (3,5):
        for a in (2,6,7,11):
            assert not hit(7,b,3) and not hit(13,a,3)
            for j in range(2,26):
                if j!=3:
                    assert hit(7,b,j) or hit(13,a,j)
        for p, rs, missing in ((23,(15,20),(4,33)), (47,(6,8),(3,33))):
            for a in rs:
                assert all(not hit(7,b,j) and not hit(p,a,j) for j in missing)

    order3=[((3,2),(q,a)) for q,rs in joint(5,7).items() if q!=3 for a in rs]
    assert not investigate7(order3,(2,4))
    paired=[(u,v) for u,v in combinations(signatures,2) if u[0]!=v[0]
            and signatures[u]|signatures[v]==set(J)]
    residual=[((r,a),(q,b)) for r,aa,j,h in ((23,(15,20),4,33),(47,(6,8),3,33))
              for q,rs in joint(j,h).items() if q!=r for a in aa for b in rs]
    out=investigate7(paired+residual,(3,5))
    out={ps:sorted(b for b in bs if 13 not in ps or b%13 not in (2,6,7,11))
         for ps,bs in out.items()}
    out={ps:bs for ps,bs in out.items() if bs}
    expected={(7,11,17):8,(7,17,23):16,(7,17,47):8,(7,17,61):8,
              (7,17,73):8,(7,17,103):8,(7,23,29):8}
    assert {ps:len(bs) for ps,bs in out.items()}==expected

    with Path(__file__).with_name('finite-7-without-5.csv').open('w',newline='') as f:
        csv=writer(f,lineterminator='\n')
        csv.writerow(('p','q','r','modulus','residue'))
        for ps,bs in sorted(out.items()):
            for b in bs:
                assert b>=5
                j=2
                while b**(j-1)*(b-1)+1<=max(ps):
                    assert any(d>p and d%p==0 for k in range(1,j) for p in ps
                               if (d:=b**j+1-b**k))
                    j+=1
                csv.writerow((*ps,prod(ps),b))
            print(ps,prod(ps),len(bs),min(bs))
    print("Verified six auxiliary primes for the branch containing 5.")
    print("Verified 64 finite residue rows with 7 and without 5, outside the variable family.")

if __name__=='__main__':verify_structure()
