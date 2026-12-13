"""Independent threshold and modular witness checks for the variable-prime family."""
from math import isqrt,lcm,prod


def primes(stop):
    return [p for p in range(2,stop+1) if all(p%d for d in range(2,isqrt(p)+1))]


def crt(rows):
    value,step=0,1
    for residue,modulus in rows:
        value += ((residue-value)*pow(step,-1,modulus)%modulus)*step
        step *= modulus
    return value,step


def covers_residues(base, ps):
    witnesses = {}
    for p in ps:
        first = {}
        for k in range(1,p):
            first.setdefault(pow(base,k,p),k)
        witnesses[p] = first
    stop = max(ps)+lcm(*(p-1 for p in ps))
    assert all(any(witnesses[p].get((pow(base,j,p)+1)%p,j)<j for p in ps)
               for j in range(2,stop))


def main():
    for q in (13,19,31,37,61,97,127):
        ps=primes(q)
        assert q in ps and q%6 == 1
        roots = [a for a in range(q) if (a*a-a+1)%q==0]
        assert len(roots) == 2
        small = [p for p in ps if p<q]
        for a in roots:
            rows = [(2 if p in (5,11) else 0,p) for p in small]+[(a,q)]
            b,step=crt(rows)
            if b<q:
                b+=step
            assert b*b-b+1>q
            assert (b*b-b+1)%q==0
            assert all((b*b-b+1)%p!=0 for p in small)
            assert b%15 not in (2,8) and b%35 not in (3,12,17,33)
            covers_residues(b,(5,11,q))
        print(f"q={q}, both roots and all strict threshold checks passed")
    assert [(pow(2,j,11)+1-pow(2,k,11))%11 for j,k in
            ((6,5),(18,2),(30,1),(42,4),(54,9))] == [0]*5


if __name__ == "__main__":
    main()
