# Six-prime covers and a counterexample to the triangular conjecture

**16 ≤ τ(6) ≤ 23.** In particular τ(6) exceeds binom(6,2) = 15.
These are computer-assisted bounds. This historical argument was superseded by the
[exact classification](classification.md) and its [Lean proof](../LEAN_LOWER.md).

For an integer b ≥ 2, a prime serves j ≥ 2 when it properly divides
D(j,k) = b^j + 1 − b^k for some 1 ≤ k < j. A cover serves every j.
A genuine six-prime cover has six distinct members and its base admits
no smaller cover, even using other primes. A universal set must meet
every such cover across all bases.

## Reproduce from the repository root

Use standard Python 3.10+ with assertions enabled.

~~~sh
python -B research/six-covers/upper_six.py
python -B research/six-covers/lower_six.py research/six-covers/witnesses.txt 15
python -B research/six-covers/independent.py 15
~~~

The lower checks use the same input data and different proofs of the
reduction to five-element edges. Neither requires the discovery search,
a SAT solver, a network connection or any third-party library.

## Upper bound

Assign one witnessing prime to each j in {2,3,4,5,6,7,9}. Some prime
serves two of them if there are at most six primes. For each pair and
each choice of the two inner exponents, the checker evaluates the
Sylvester determinant of the two trinomials by exact integer elimination.
It verifies nonvanishing, factors by trial division and scans common
roots modulo the prime factors. A common root makes the determinant
zero modulo that prime. The union is precisely

    3 5 7 11 13 17 19 23 29 31 37 41 47 53 59 61 67 71 73 79 103 167 197

This argument allows arbitrary bases and needs no minimality hypothesis.

## Genuine witnesses

Each of the 291 lines in witnesses.txt gives b, six primes and six
separating exponents. The checkers verify primality and that every
prime is below b²−b+1, a lower bound for all the differences. They
test all j from 2 through the largest prime by modular arithmetic.

For the tail, two primes p and q have b as a primitive root and
different 2-adic valuations of p−1 and q−1. For j above the largest
prime all nonzero residues modulo p have appeared among earlier powers.
Failure at p requires b^j = −1 modulo p, or j = (p−1)/2 modulo p−1.
This forces v₂(j) = v₂(p−1)−1. Failure at both primes is impossible.
The second checker directly tests incompatibility of the two congruences.

For each separating j form P_j(b), the product of D(j,k) over all k.
The six products are pairwise coprime, so any cover requires at least
six different primes. This rules out all smaller covers, irrespective
of which primes were used to find the row.

## Why a universal set of size at most 15 must hit each five-element edge

Delete the prime serving j = 2 from each row. There is exactly one
such prime by separation. In all rows it exceeds 7. The other five
primes form the edge. Here are two ways to justify this deletion.

### Finite proof

For each edge the independent checker constructs 16 covers with
different sixth primes q > 199. It preserves the five residues, adds
a root of X²−X+1 modulo q, and sets unused small-prime residues to
zero by CRT. It rechecks the full genuine-cover conditions above for
each successful base, discarding failures. Thus 4,656 genuine covers
suffice. A set of size at most 15 missing an edge would have to
contain all 16 distinct replacements for that edge.

### General replacement lemma

For any row as above with b ≥ 4 and anchor p > 7 serving exponent 2,
every finite universal set meets the edge. This argument also applies
with other cover sizes if the number of separating indices equals
the size and includes 2.

First, trinomials belonging to different separating indices have
nonzero resultant. Otherwise they share a monic positive-degree
integer factor by Gauss's lemma. All its roots have modulus at most
2 by the monic root bound, so its absolute value at b is at least
(b−2) to its degree, contradicting coprimality.

Choose N divisible by 6, all primes dividing these finitely many
resultants, all original primes and every member of a proposed finite
universal set. Take N ≥ 6 and any prime q dividing N²−N+1. It lies
outside the excluded primes. Preserve the five other residues, impose
N modulo q, and impose zero at all resultant primes outside the five.
Take an arbitrarily large positive CRT lift. No prime can now divide
two separating products. Indeed any such prime divides a resultant,
and its preserved or zero residue rules this out.

For any root x of X²−X+1 modulo a prime greater than 7, the powers
repeat with period six. In the basis 1,X they cycle through
1, X, X−1, −1, −X, 1−X. The norm of each possible difference
X^j+1−X^k is either zero or has prime divisors only among 2,3,7
(by substitution in a²+ab+b²). In the latter case the difference
cannot vanish at x. Thus the entire divisibility pattern is identical
for the old and new anchor, including the restriction k < j. The
large lift ensures properness. This gives a genuine cover whose
anchor avoids the proposed set.

## Exact finite decision

The 291 distinct edges have 43 vertices. Intersecting a proposed
transversal with this support never loses an edge. The first checker
branches on including or excluding a most frequent remaining vertex.
It prunes when even the sum of the largest remaining degrees is too
small, a residual edge is empty, or a greedy disjoint packing exceeds
the remaining budget. It visits 297,465 nodes.

The second branches on the first selected member of a residual edge
and excludes earlier members in subsequent branches. Its disjoint
packing bound uses only still-available vertices. It visits 2,747,512
nodes. Neither tree admits a transversal of size at most 15.

The rows were found by choosing residues independently, covering the
first missing exponent, checking the primitive-root tail and lifting
by CRT. Short transversals of the accumulated edges supplied avoidance
sets for subsequent searches. The prime cutoff 199 concerns discovery
only. There is no cutoff on the universal sets excluded by the proof.
