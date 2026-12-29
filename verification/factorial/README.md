# Two further terms of A067530

The two exhaustive traversals give **a(36) = 352028148883** and
**a(37) = 850717265263**. They find exactly 37 terms in
3 ≤ n ≤ 16! = 20,922,789,888,000. The [indexed list](b067530.txt)
is a proposed update, not an OEIS submission.

For every m ≥ 2 with m! < n, the difference n−m! must be prime or 1.
At both new terms the eligible indices are exactly 2 through 14.
All 26 differences are prime.

## What was proved in Lean

[FactorialWitness.lean](FactorialWitness.lean) proves membership of
each new value, including the cutoff at 15!, with recursive Lucas
primality certificates. The two member theorems compiled and passed
leanchecker with Lean 4.30.0. Each reports only propext, Classical.choice
and Quot.sound. These proofs establish membership. The indices and
absence of any other term through 16! rely on the numerical traversals.

From the repository root with the pinned Lean setup, run

~~~sh
lake exe cache get Mathlib.NumberTheory.LucasPrimality Mathlib.Data.Nat.Factorial.Basic
python -B verification/factorial/generate.py
lake env python -B research/replay.py FactorialWitness
~~~

The generator uses the Lucas verifier from Base4Witness.lean, with
40 halving steps. The modular exponentiation identity holds regardless
of the step bound. The list of witnesses is checked by the kernel.

## Numerical replays

From this directory run the Python 3.10+ standard-library search, then
the C# search in PowerShell 7 in a fresh session.

~~~powershell
python -B sieve.py
Add-Type -Path ./FactorialCheck.cs -CompilerOptions '/optimize+'
[FactorialCheck]::Run(16)
~~~

Both runs start at 3. Both return the full list, so comparison does
not require assuming the previous published bound. The two searches
use a common elementary fact. When n−m! exceeds every sieving prime,
a zero residue modulo any one of those primes proves compositeness.
A smaller positive difference, including 1 or a prime equal to the
sieving prime, must be handled separately.

The Python run begins a new band at m!+212, using only factorials
whose differences exceed 211 throughout the band. It enumerates the
allowed residues r modulo W, the product of the first five primes,
extending the product through 19 for large bands. For a remaining
prime p, in n = r + Wt the forbidden classes are
t + r/W = m!/W modulo p. Division denotes modular inversion. A
periodic bit vector of allowed classes is shifted to this phase for
each block of t. The intersection therefore retains every possible
term. The repeated byte pattern has eight copies of the p-bit period
and enough padding for every phase. The final two bands leave 281,246
and 2,628,870 candidates respectively.

The C# traversal tests the first 257 integers after each factorial
directly. For the rest of each band up to the next factorial, it
builds residue classes incrementally by CRT through 19. It evaluates
each remaining prime through 257 by direct remainder lookup on n.
The final two sieved intervals leave 179,868 and 1,622,246 candidates.

Both programs use Fermat's necessary condition a^d = a modulo d for
prime d to reject composites, with bases 2 and 3 respectively. They
accept 1 separately and prove primality of each remaining difference
by trial division through the square root. Fermat pseudoprimes cannot
lead to a false positive. No conclusion about finiteness follows.

## Reporting status

The [pinned OEIS entry](https://github.com/oeis/oeisdata/blob/60567c3605c2f31af858d85360bd6401a7f0112d/seq/A067/A067530.seq)
ends at 724927333. The earlier exclusion through six billion is credited
to Sean A. Irvine. No priority claim is made. Check pending drafts
before proposing the two terms and the new exclusion.
