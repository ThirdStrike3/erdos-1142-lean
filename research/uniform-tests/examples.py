from math import gcd, lcm, prod, isqrt

examples = [
    (498, (5,11,13,23), (2,6,7,18)),
    (5541877005, (11,13,19,29,151), (2,3,4,5,6)),
    (528947457588680130, (19,23,29,31,59,73), (2,3,4,5,6,17)),
]

def verify(b, P, J):
    assert len(P) == len(set(P)) == len(J) and 2 in J and b >= 4
    assert max(P) < b*b-b+1
    assert all(p>=2 and all(p%d for d in range(2,isqrt(p)+1)) for p in P)
    anchor, = [p for p in P if (b*b-b+1)%p == 0]
    assert anchor > 7
    z = 1
    for j in J:
        w = prod(b**j+1-b**k for k in range(1,j))
        assert gcd(z,w) == 1
        z *= w
    periods = []
    for p in P:
        assert b%p
        periods.append(next(i for i in range(1,p) if pow(b,i,p)==1))
    seen = {p:set() for p in P}
    for j in range(2, max(periods)+lcm(*periods)+1):
        for p in P:
            seen[p].add(pow(b,j-1,p))
        assert any((pow(b,j,p)+1)%p in seen[p] for p in P)
    print(b, anchor, periods, lcm(*periods))

if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    for row in examples:
        verify(*row)
