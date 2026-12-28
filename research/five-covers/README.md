# Five-prime universal hitting sets

Let tau(5) be the minimum size of a prime set meeting every genuine
five-prime cover. The definition of cover uses a proper divisor of
b^j + 1 - b^k at every j ≥ 2, with 1 ≤ k < j. A genuine five-prime
cover is a five-element cover at a base admitting no cover of size
at most four, even with primes outside the five-element set.

The formalized result is **tau(5) = 10**. The unique minimum universal
set is **{3, 5, 7, 11, 13, 17, 19, 23, 41, 59}**. This set even meets
all covers of size at most five. The lower bound uses genuine covers.
The [paper](../modular-covers/small-modular-covers-proof.pdf) gives
the proof in Section 12.

## Uniqueness

The 95 rows proving the lower bound admit 3,078 transversals of size
ten. Adding the first 49 rows in `uniqueness.txt` leaves two possibilities.
The last row, at base 45797007195229290, meets the proposed set only at
59 and rules out replacing 59 by 29.

The checker verifies all 145 rows and deletes each proposed prime in
turn from all edges. None of the ten reduced families admits a transversal
of size at most ten. Hence any such transversal contains the entire set,
even when the ambient prime universe is unrestricted.

## Lean proof

[FiveOptimal.lean](FiveOptimal.lean) proves
`ModularCovers.Five.minimum_universal_iff` for arbitrary sets of natural
numbers. Universality requires primality of every member and a hit on
every genuine five-prime cover. The comparison uses `Set.encard`, so
there is no bound on the universe of possible primes.

From the repository root with the pinned Lean toolchain and Mathlib
dependencies available, run

```sh
lake env python3 -B research/replay.py FiveOptimal
```

The script builds the dependencies in order in a temporary directory
and runs `leanchecker`. The final theorem prints its axioms. The proof
uses Lean's native evaluator for the large finite checks, including
`bv_decide` for the Boolean circuit. Replaying the proof terms does
not independently recompute native evaluation axioms. The Python
calculations below offer a separate check.

### Kernel checks added on 28 December

Three former native checks now use the kernel. The elaborator quotes
the candidate primes, patterns and witness rows as literal lists.
The kernel checks the mathematical statements about those lists.
The quoting step supplies data and does not assert any theorem about
the parser. In particular the edge projection is checked against the
separately stated 145 edges. The sparse-pattern existence test also
uses kernel reduction.

For the 344 candidate primes the checker verifies 2, 3 and 5 separately.
For each other candidate p it checks p ≥ 2, p < (n+1)² and gcd(p,n!) = 1,
with n chosen from 5, 25 and 500. A divisor from 2 through floor(sqrt p)
would divide n! and contradict the gcd. The axiom report for
primes_checked contains only propext, Classical.choice and Quot.sound.

The final theorem's native dependencies fell from nine to six.
These are the two Bézout table checks, the dense residue check, the
four-slot pattern exclusion, the witness arithmetic and the Boolean
uniqueness circuit. The ten modules passed leanchecker with the pinned
Windows Lean 4.30.0. No kernel-only claim is made for the final theorem.

### Why the Lean upper bound uses fewer exponent pairs

[FiveTables.lean](FiveTables.lean) checks integer polynomial identities
with the four-prime project's Bézout verifier. For each allowed pair of
witness exponents it checks that a polynomial combination is constant
and divides the sixteenth power of the product of the listed primes.
The list itself is checked for primality. The exponent-two prime is
excluded from all 19 tests by the smaller list {2,3,7} and parity.

For the other primes, only pairs among the first **12** tests are
needed. A prime serving two of those indices must occur in a pool of
344 primes. [FiveResidues.lean](FiveResidues.lean) allows any prime
serving at most one early test to serve *all seven* later tests.
For each non-excluded pool prime it checks every base residue. The
resulting 146 patterns are upper bounds on the tests that a prime
can serve. Each set bit represents an exponent, including bit 126.

[FiveUpper.lean](FiveUpper.lean) takes the first unmet test, branches
on every pattern containing it and removes the tests in that pattern.
Even allowing pattern reuse, four slots never suffice. The theorem
`five_meets` permits lists of length at most five with repetitions.

The first two lines of [five-tables.txt](five-tables.txt) give the
pool and bit masks. The remaining lines give one table per exponent
pair. Semicolons separate identities and a colon separates the two
coefficient lists in ascending degree order. To regenerate the file
with the Python standard library, run
`python3 -B research/five-covers/generate_five.py`. The generator is
outside the trusted proof. Changing the input requires recompiling the
Lean modules.

### Witness arithmetic and uniqueness

[FiveRows.lean](FiveRows.lean) reads the three witness files, checks
their prime lists against the circuit inputs and proves `all_genuine`.
For a progression r + tn a leaf uses one fixed positive k below r.
The order d divides t and the modular equality at r holds, so the
entire progression is served. A split partitions n into residue
classes. The checker requires every branch to succeed. All listed
primes are below the base, ensuring strict properness. Pairwise
coprimality at the five designated indices forces five different
divisors in every cover, even without assuming their primality.

[FiveUnique.lean](FiveUnique.lean) proves that every selection hitting
these rows with at most ten support primes contains the ten required
primes. The last step in FiveOptimal compares the support count with
the cardinality of the entire proposed transversal.

## Independent Python checks

From the repository root with Python 3.10 or later and assertions enabled,

```sh
python3 -B research/five-covers/unique.py
# Optional check of the original 95-row lower bound
python3 -B research/five-covers/check_ten.py
python3 -B research/five-covers/universal_ten.py
```

The earlier lower checker verifies 37 rows in `strengthened.txt` and 58 more in
`additional.txt`. It tests every pair of differences across different
separating exponents and tracks the powers seen before each exponent.
It branches on including or excluding a prime, pruning by the sum of
the largest possible hit counts and by packing disjoint residual edges.
No nine primes meet all 95 edges. The size-ten example printed by this
checker is only a transversal of the finite family.

To construct additional rows we combined modular power profiles by the
Chinese remainder theorem, then checked the separating exponents at
the actual base. For example, at b = 298856719013039187 the primes
5, 31, 37, 61, 97 cover every exponent. The products at 2, 3, 6, 18, 54
are pairwise coprime. This row avoids the unique six-element transversal
of the earlier 37 rows. The proof only needs the supplied witnesses.

## Why ten primes suffice

Suppose a cover avoids the displayed universal set. All differences
are odd. Reserve a prime q serving exponent 2, so b² − b + 1 vanishes
modulo q. Use the fourteen exponents

    K = {3,4,5,6,7,9,11,12,13,15,17,18,19,21}

and the additional tests 23, 24, 25, 33, 126. For every allowed k,
reduce X^j + 1 − X^k modulo X² − X + 1 to a + cX. If q serves j it
divides (a + cb)(a + c(1−b)) ≡ a² + ac + c² modulo q. All these
norms are nonzero and their prime factors lie in the displayed set
or equal 2. Thus q serves none of the tests.

At most four other primes remain. Any prime serving two distinct
indices in K divides a nonzero resultant of two corresponding
trinomials. Enumerate every such prime and every common root, keeping
the **same base residue** for each prime. A signature records every
index served by that residue, allowing divisibility without properness.
This relaxation includes every actual cover.

A dynamic program taking at most one residue per prime finds that
0, 1, 2, 3 primes serving multiple indices can jointly cover at most
0, 7, 11, 12 indices of K respectively. In each case even one extra
index per remaining slot leaves a gap. Thus all four slots must use
enumerated residues. Branching on an uncovered index gives 240 distinct
assignments covering K. Their first failures among the additional tests
are as follows.

| Exponent | Assignments eliminated |
| ---: | ---: |
| 23 | 16 |
| 24 | 112 |
| 25 | 48 |
| 33 | 48 |
| 126 | 16 |

This exhausts the possibilities. The additional tests require no new
pair resultants since the four primes and residues are already fixed.

## Earlier lower-bound method

At every recorded base the five listed primes cover every exponent.
For each prime with a nonzero base residue, take its multiplicative
order and record the first positive exponent giving each power
residue. A prime dividing the base cannot serve. After the maximum
order, eligibility of the first exponent is automatic and witness
availability is periodic with period the least common multiple of
the orders. The checker verifies the prefix and one full period.
Every difference is at least b² − b + 1, and the checker requires
the largest recorded prime to be strictly smaller.

The five products of differences at the designated separating exponents
are pairwise coprime. Thus any prime can serve at most one of those five
exponents. This establishes genuineness against all possible smaller
covers. Intersecting any hypothetical hitting set with the union of
these witness edges preserves every hit. The transversal recursion
chooses an unhit edge and tries every member of the edge, so it misses
no hitting sets even when the original prime universe is unbounded.

```sh
python3 -B research/five-covers/lower.py
python3 -B research/five-covers/search.py --max-base 20000 --max-prime 97 --last-exponent 18
```

The latter scan produces 2,162 rows and 1,751 distinct prime sets.
It uses the first clique of five coprime products found at each base.
Its bounds are search parameters. The fixed witness list suffices to
reproduce the stated lower bound. The optional CRT search targets
specific proposed transversals by combining prime residues.

## Earlier unbounded upper check

The checker uses the fourteen exponents K from the four-cover
certificate. For a set containing 3 and 7, any missed cover must have
some prime serving exponent 2. The checked resultants imply that this
prime cannot serve an exponent of K. Four other primes must cover K.

For any two distinct exponents of K, all eligible polynomial-pair
resultants are nonzero. A prime serving both exponents divides one of
those resultants. The program factors them exactly, finds common roots
by polynomial gcd over the prime field, and takes the complete modular
signature on K at each root. Primes with fewer than two hits are
overapproximated by an arbitrary singleton. The recursive search either
removes one exponent using a singleton or selects a signature containing
it, with at most four slots and no repeated known prime. Residues are
allowed independently and strict properness is relaxed. Thus failure
to cover K in this relaxation certifies an unbounded upper bound.

The size-ten search starts at {3,7}. At each step any successful set
must meet the known primes from the current relaxation survivor, so it
branches on them. It found no size-ten certificate using this
relaxation. Survivors can be spurious and the mandatory 3 and 7 are
specific to this method. The proof above resolves this by retaining the residues.

```sh
python3 -B research/five-covers/upper.py --size 10
```

## Explicit bounds and the triangular test

The earlier check gave **6 ≤ tau(5) ≤ 11**. The upper bound holds
even if the five-prime covers are allowed to be non-genuine.

The upper certificate uses exponents 3, 4, 5, 6 and 7 in addition
to exponent 2. A cover missing 3 and 7 has four primes available
for those five exponents, so at least one prime serves two. The
certificate includes 3, 7 and every prime with a common root for
one of the eligible pairs of polynomials at those five exponents.
Checking ten pairs of exponents gives this universal set:

    3 5 7 11 13 17 19 23 41 59 67

The checker minimizes this particular pigeonhole bound over
five-element subsets of K. Its size 11 and the failed size-ten
signature experiment left the triangular prediction open at that stage.

The 37 checked covers in `strengthened.txt` leave exactly one
size-six transversal, {3,7,11,13,17,19}. This is a necessary
condition for a universal set of size six, conditional on such
a set existing. The first additional witness rules out that set. To regenerate these added rows, save the bounded
scan above as `pool.txt` and run the selector.

```sh
python3 -B research/five-covers/pair_bound.py
python3 -B research/five-covers/lower.py research/five-covers/strengthened.txt
python3 -B research/five-covers/select_witnesses.py research/five-covers/witnesses.txt pool.txt
```

`python3 -B research/five-covers/independent.py` rechecks the explicit
upper certificate by integer polynomial elimination and direct modular
scans. It also independently enumerates five- and six-element subsets of
the witness support. The signature search accepts `--extra` exponents
and rejects them if any required resultant is zero.

A second size-ten test deletes 67 from the explicit eleven-prime
certificate and augments K with 23 and 25. The relaxation still
admits signatures from 29, 37, 53 and 67. This is a reproducible
obstruction to the strengthened check, without establishing an
actual five-prime cover.

```sh
python3 -B research/five-covers/upper.py 3 5 7 11 13 17 19 23 41 59 --extra 23 25
```
