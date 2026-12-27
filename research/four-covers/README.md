# Universal sets for genuine four-prime covers

For an integer base b ≥ 2, a set of primes covers b if for every j ≥ 2
some member p properly divides F(j,k) = b^j + 1 − b^k for some 1 ≤ k < j.
Proper means 1 < p < F(j,k). A four-element cover is genuine if no set of
at most three primes covers the same base, even using other primes.
A universal set of primes intersects every genuine four-element cover
over all bases. Minimum refers to cardinality.

**Lean-verified result.** The minimum is six. The complete list is

- {3, 5, 7, 13, 17, 19}
- {3, 5, 7, 17, 19, 41}

In fact both sets meet every four-element cover. See [the combined theorem](FourOptimal.lean), [lower bound](FourLower.lean) and [upper bound](FourUpper.lean). Run the [sequential checks](../UPDATE.md) for replay.
No claim of priority is intended.

## Why the upper bound is finite

Fix either listed set and suppose a cover avoids it. Relax proper
divisibility to divisibility. The prime 2 never contributes by parity.
Use the following exponent sets.

    J = {3,4,5,6,7,9,11,12}
    K = J ∪ {13,15,17,18,19,21}

A prime serving two exponents must divide the resultant of the two
corresponding polynomials X^j + 1 − X^k. Indeed the vector of successive
powers of b, starting with 1, is a nonzero null vector of the shifted
coefficient matrix modulo p.

1. For j = 2 only k = 1 is available. Pairing this polynomial with
   every allowed polynomial for K gives nonzero determinants with prime
   divisors confined to {2,3,7}. Thus one prime is unavailable throughout K.
   The choice of K matters. At (8,1) the determinant vanishes since
   X² − X + 1 divides X⁸ − X + 1.
2. For distinct exponents in J, all 1,013 polynomial pairs give nonzero
   determinants with 67 distinct prime factors in total, largest 3203.
   For each possible prime outside the avoided set and {2}, enumerate
   every residue of b and record which exponents in K it serves. Keep
   only records serving at least two elements of J.
3. A retained record serves at most five elements of J. Two records
   for different primes together serve at most six. Thus all three
   remaining primes must have retained records, since every other prime
   would supply at most one element of J. With no retained records the
   three primes supply at most three.
4. Enumerating records for three distinct primes gives the following counts.
   Allowing independent residues can only enlarge the possibilities.

| Avoided extra prime beyond 3,5,7,17,19 | Prime and record pairs | Prime triples serving J | Serving K |
|---|---:|---:|---:|
| 13 | 148 | 11 | 0 |
| 41 | 145 | 5 | 0 |

This contradicts coverage in either case.

## Why the lower bound excludes all smaller covers

Each line of witnesses.txt gives a base, four distinct primes and four
exponents. For example, base 44 has cover {3,7,17,37} and separating
exponents 2,7,9,13. For each row the largest prime is strictly below
b² − b + 1, a lower bound on every difference because k ≤ j−1.
For a prime p the positive powers repeat with period p−1, including
when b is zero modulo p. At j ≥ max p the entire range 1 through p−1
is available for every p. Checking from 2 through max p plus the least
common multiple of the periods minus one therefore suffices.

For each separating exponent j form the product of F(j,k) over all
allowed k. The four products are pairwise coprime. A prime anywhere
can serve at most one of these four exponents, so three primes cannot
cover this base. This also explains why deleting any prime in a row
breaks coverage.

Any universal set still hits all 42 rows after intersection with their
14-prime support. Enumerating subsets of that support through size six
gives exactly the two displayed sets and no smaller ones. Hence no
outside prime can occur in a minimum set. Each row is necessary for
this particular certificate, as checked by deletion. This does not
establish that 42 is the least possible number of rows.

## Reproduction

From this directory with Python 3.10 or later and assertions enabled, run

    python3 -B verify.py
    python3 -B independent.py
    sha256sum -c SHA256SUMS

Search and optimization only selected the input rows. The checks use
the standard library and exact arithmetic. The second program eliminates
leading terms by integer cross multiplication, preserving common roots
until a nonzero constant is reached. Extra factors are harmless. It
accumulates reachable unions one prime at a time. For the rows it checks
successive powers until the sets of earlier powers have stabilized and
the vector repeats, compares individual differences by gcd, and branches
on a member of each first unhit row. Every hitting set contains a branch
that reaches a solution. The zero determinant and strict equality at
b = 3, j = 2, p = 7 serve as boundary controls in the first program.
