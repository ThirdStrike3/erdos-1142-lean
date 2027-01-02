# Exact minimum for six-prime covers

**τ(6) = 22.** One minimum universal set is

    3 5 7 11 13 17 19 23 29 31 37 41 43 47 53 59 61 67 73 79 101 113

This disproves the proposed formula τ(m) = binom(m,2), which predicts
15 at m = 6. The result is computer-assisted. The checks below are
standard-library Python, for the exact result. A [separate Lean proof](../LEAN_LOWER.md) proves both directions of the classification using only standard axioms, down from seven native checks in the v1 review draft. The [full classification](classification.md) proves there are exactly 17 optimal sets. The [initial certificate](initial.md) proves 16 ≤ τ(6) ≤ 23
and gives a shorter independent route to the counterexample.

We require a prime to divide b^j + 1 − b^k properly for some
1 ≤ k < j at each j ≥ 2. A genuine six-prime cover admits no smaller
cover at that base b ≥ 2, even with primes outside the six.
Universality means meeting all genuine covers over all bases.

## Reproduce from the repository root

Use Python 3.10+ with assertions enabled.

~~~sh
python -B research/six-covers/upper22.py
python -B research/six-covers/strengthened.py
~~~

## Upper bound for all covers of size at most six

Suppose a cover avoids the displayed set. Reserve a prime dividing
b²−b+1 for exponent 2. Modulo this prime the powers cycle with order six.
For j from 3 to 180 discard the classes 2 and 4 modulo 6, except keep
4 itself. For every remaining j and every k the checker reduces the
trinomial modulo X²−X+1. The norm of the remainder is nonzero and
has no prime factors outside 2, 3, 7. Thus the reserved prime cannot
help on these tests. The prime 2 never divides any difference.

For s slots left, choose s+1 distinct outstanding tests. Two must use
the same prime. For every such pair j,h and every k,t in range, verify
that the integer Sylvester determinant is nonzero and factor it by
trial division. Any simultaneous witness prime divides this resultant.
For each permitted prime factor compute the polynomial gcd over the
prime field and find all its roots by solving a linear equation or
by exhaustive enumeration. For each root record the set of tests it
serves, allowing divisibility alone. This relaxation includes every
proper-divisor witness. Merge identical sets only for the same prime.

Branch over these options, discarding primes already used. Subtract
all tests served and reduce s by one. The chosen indices are checked
at every step. The preference list avoids expensive pairs, and the
fallback skips 30 when 6 is present because of a zero resultant.
Every visited pair is checked independently of this heuristic.

All 232,508 leaves at zero slots still have a missing exponent. Counts
at 5, 4, 3, 2, 1 slots are 1, 5, 65, 1,263, 21,792 respectively.
There are 77 distinct exponent pairs. No bound on the primes in an
unknown cover is imposed.

## Lower bound for genuine covers

The [initial proof](initial.md) explains the primitive-root tail test,
the six pairwise coprime products and the replacement lemma. We use
that lemma here. In particular the exponent-2 prime can be removed
from a row when it exceeds 7. Any proposed finite universal set missing
the remaining primes can be avoided by choosing a new anchor outside it.

The first 291 numerical rows are in witnesses.txt. The next 1,079 are
in extended.txt. Each gives the base, six primes and six separating
exponents. Of these 1,370 rows, 233 retain the prime 3 at exponent 2
and 23 retain 7. The other 1,114 give five-element edges.

### Eight further CRT rows

Each line of residues.txt gives five pairs (prime, residue). Use the
six separating indices 2, 3, 6, 18, 54, 162. The checker crt.py proves
that trinomials from distinct indices are coprime over the rationals.
It checks polynomial gcds modulo 2 and, when necessary, one of the
primes 1009, 1013, 1019. A common monic factor over the rationals
would give a common monic integer factor and survive every reduction.

Fix any proposed finite transversal missing the five primes. Take a
prime q outside the transversal, the five primes, all primes through 7
and all cross-resultant factors, with a root of X²−X+1. Such a q is
obtained by taking a prime divisor of N²−N+1 with N a large multiple
of all excluded primes. Impose that root modulo q, impose the five
given residues, and impose zero at every other cross-resultant prime.
CRT permits arbitrarily large positive bases.

The new anchor serves precisely 2,8,14,... and 10,16,22,... by the
six-power cycle. In particular it serves just 2 among the separating
indices. Each given residue serves exactly one separating index and
their union with the anchor covers the initial segment through the
larger of 162 and the five primes. Two primitive roots at primes with
different 2-adic valuations of p−1 cover the entire remaining tail.
A large lift ensures properness. A prime shared by two separating
products would divide a cross-resultant and cannot occur at any of
the imposed residues. This proves genuineness and forces each of
these five-element edges.

### Excluding every set of size at most 21

There are 1,378 distinct edges on 51 primes. Intersect any proposed
transversal with this finite support. The checker maintains bit sets
of uncovered rows grouped by their remaining number of available
vertices. An empty residual edge is impossible to hit. A singleton
forces its vertex. Next greedily pack disjoint residual edges, choosing
short edges first. Each packed edge requires a different selection.

Otherwise branch on a most frequent available prime. Inclusion removes
all incident rows and costs one unit. Exclusion moves each incident
row down one size class. The search checks that it never reaches an
empty family within budget. It visits 1,207,159 nodes. This proves the
lower bound for arbitrary prime sets. No choice made in the discovery
search is a hypothesis of the certificate.
