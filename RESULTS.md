# Results and OEIS reporting status

## Reporting review on 29 December 2026

The 15 entries cited below were checked against the
[OEIS data mirror](https://github.com/oeis/oeisdata/tree/60567c3605c2f31af858d85360bd6401a7f0112d/seq).
Pending drafts are outside that comparison.

* **A067530** has 35 listed terms. Two further terms are
  **a(36) = 352028148883 and a(37) = 850717265263**.
  [Membership proofs and both searches](verification/factorial/README.md)
  give exactly 37 terms through 16! numerically. The Lean proofs
  establish membership only. No OEIS submission has been made here.
* A067526 now credits Adam Whiteley with the bound through 2^116.
  The earlier draft note below is historical. The stronger formal and
  numerical endpoints in the [research update](research/UPDATE.md)
  remain beyond the entry. A039669 still records Alekseyev's 2^120.
* The base-4 term 212973348315 remains absent from A067528 and
  A100348. The base-3 and base-5 bounds and the counting identities
  in the earlier table remain candidates for reporting.

## Earlier register


See the [27 December update](research/UPDATE.md) for later verified endpoints. The tables below record the earlier comparison with OEIS.

This register covers four bases and related counting sequences. A strict term has every eligible difference prime. A relaxed term may also have a difference of 1. In both cases we take n > b and positive k with b^k < n. All project endpoints below are inclusive. A last observed term need not be the final term.

## Findings to check against OEIS before reporting

Compared on 20 December 2026 with the public [OEIS data mirror](https://github.com/oeis/oeisdata/tree/44796b6a021f8a455bdb1e726f06fd8086ba366f/seq). Each entry links to the pinned text used for comparison. The README links to live entries. These are omissions I found in that snapshot. Pending drafts, recent edits and other publications may contain the results. The two additional base 4 entries are the same integer. No claim of priority is intended.

| Entry | What the entry already reports | Result to consider reporting |
| --- | --- | --- |
| [A067527](https://github.com/oeis/oeisdata/blob/44796b6a021f8a455bdb1e726f06fd8086ba366f/seq/A067/A067527.seq) | Max Alekseyev excludes additional terms below 3^36. | Exactly 20 through 3^45 in Lean and through 3^52 numerically. Allowing 1 adds only 4 and 10 for all n > 3. |
| [A067528](https://github.com/oeis/oeisdata/blob/44796b6a021f8a455bdb1e726f06fd8086ba366f/seq/A067/A067528.seq) | T. D. Noe lists 102 terms with no others below 2 × 10^9. | **a(103) = 212973348315.** Exactly 103 through 4^19. The unrestricted identity with A100348 now has a formal proof. |
| [A100348](https://github.com/oeis/oeisdata/blob/44796b6a021f8a455bdb1e726f06fd8086ba366f/seq/A100/A100348.seq) | Michel Marcus lists 100 terms. The entry excludes others below 10^9. The comment already identifies 5 and 17 as the extra terms in A067528. | **a(101) = 212973348315.** Exactly 101 through 4^19. Cite the original observation when describing the proof. |
| [A067529](https://github.com/oeis/oeisdata/blob/44796b6a021f8a455bdb1e726f06fd8086ba366f/seq/A067/A067529.seq) | Michel Marcus lists 66 terms. T. D. Noe suggests 7726572 as the last term. | Exactly 66 through 5^20 in Lean and through 5^21 numerically. Allowing 1 adds only 6 for all n > 5. |
| [A397307](https://github.com/oeis/oeisdata/blob/44796b6a021f8a455bdb1e726f06fd8086ba366f/seq/A397/A397307.seq) | Counts prime differences with positive exponents and compares the count with A109925. | For n ≥ 4 equality with floor(log2(n−2)) characterizes A067526 exactly. |
| [A109925](https://github.com/oeis/oeisdata/blob/44796b6a021f8a455bdb1e726f06fd8086ba366f/seq/A109/A109925.seq) | Includes exponent zero and references the Erdős conjecture. | For n ≥ 4 the same equality set loses 4 and gains 6. This holds without an upper bound. |

## Base 2 extension and draft activity

| Entry | Reporting status | Project contribution |
| --- | --- | --- |
| [A067526](https://github.com/oeis/oeisdata/blob/44796b6a021f8a455bdb1e726f06fd8086ba366f/seq/A067/A067526.seq) | Adam Whiteley proposed a [draft](https://oeis.org/draft/A067526) on 12 December. Check the draft before further edits. | Lean certifies 10 terms through 2^118. Both searches now reach 2^135. Allowing 1 adds exactly 3, 5 and 9 at any height. |
| [A039669](https://github.com/oeis/oeisdata/blob/44796b6a021f8a455bdb1e726f06fd8086ba366f/seq/A039/A039669.seq) | Alekseyev reports no other terms below 2^120. A [working report](https://www.erdosproblemaday.com/report/1142) also discusses larger numerical searches. | Lean certifies 7 terms through 2^118. Both traversals exclude additional terms through 2^135. This goes beyond the interval discussed in that report. |

The [numerical logs](verification/base2/) cover 19 consecutive bands starting immediately after 2^116. The final band alone visits 179,404,875 leaves in one traversal and 289,807,875 in the other. Neither has an unresolved candidate. The 2^135 result was absent from both entries in the snapshot. Check the draft and subsequent publications before reporting.

## Evidence for the new term

The prior last term was 5,833,497 in both lists. For n = 212,973,348,315 the eligible exponents are exactly 1 through 18. The [18 differences](verification/higher/differences.txt) each pass trial division. [Lean checks Lucas certificates](Base4Witness.lean) independently. The [interval proof](Base4To19.lean) excludes every other strict candidate above 4^18 through 4^19. [Base4Exact.lean](Base4Exact.lean) combines this with the earlier list and the unrestricted relation. The example disproves the proposed last value. Finiteness remains open.

## Additional counting results to check against OEIS

* [A397306](https://oeis.org/A397306) already identifies the even inputs where A397307 equals one. They have the form 2^k + 2 for k ≥ 1, since the only even prime is 2.
* For even n, [A109925](https://oeis.org/A109925) equals two precisely when n−1 is in [A019434](https://oeis.org/A019434). The extra representation requires 2^k + 1 prime, forcing k to be a power of two.
* For [A175956](https://oeis.org/A175956), every equal neighbouring count is 0, 1 or 2 because one input is even. Through $2^{1048576}$ the common value is 2 only at starting indices 6 and 257. This concerns that subset of A175956, not its entire term list.
* [EvenCounts.lean](EvenCounts.lean) verifies proper divisors for Fermat numbers F(5) through F(19) using values from [A093179](https://oeis.org/A093179). The proof needs no minimality or primality of these divisors. Thus the next possible even input with count two after 65538 is at least $2^{1048576}+2$. This is a lower bound, with no claim about F(20) being prime. [Independent tests](test_even_counts.py) use modular powers and count prime-plus-power sums directly through 65539.

## Why the counting identities work

Write L = floor(log2(n−2)). Only exponents 1 through L can give a prime difference. If a further power lies below n it must equal n−1, which contributes the allowed difference 1. Thus A397307(n) = L exactly when n belongs to A067526.

Including exponent zero adds one if n−1 is prime. For odd n ≥ 5 this cannot happen. For even n ≥ 8, the two differences n−2 and n−4 are both composite, so one extra contribution cannot restore equality. At n = 4 the count rises from 1 to 2 while L = 1. At n = 6 it rises from 1 to 2 while L = 2. See [full_count and full_count_zero](RepresentationCounts.lean).

Through 2^118 and starting at 4, the equality inputs for A397307 are 4, 5, 7, 9, 15, 21, 45, 75, 105. For A109925 they are 5, 6, 7, 9, 15, 21, 45, 75, 105. Both counts are strictly below L from 106 through 2^118 by Lean. Combining the identities with the numerical base 2 exclusion extends the inequality computationally through 2^135.

## How to verify the lists

* **Base 2** — [Proof.lean](Proof.lean) proves the two finite lists and the unrestricted relation. [Numerical extension](verification/base2/) covers the subsequent search.
* **Base 3** — [TernarySmall.lean](TernarySmall.lean) checks all small terms. [Ternary45.lean](Ternary45.lean) joins the exclusion bands. The [numerical extension](verification/base3/) checks through 3^52 after the Python run through 3^45.
* **Base 4** — [Base4Terms.lean](Base4Terms.lean) holds the first 100 strict terms. [Base4Exact.lean](Base4Exact.lean) extends the list by one. Insert 5 and 17 for the relaxed list.
* **Base 5** — [Base5Terms.lean](Base5Terms.lean) holds the 66 strict terms. [Base5.lean](Base5.lean) proves both classifications. Insert 6 for the relaxed list. [Two searches](verification/higher/) extend the check through 5^21.
* [PowerRelations.lean](PowerRelations.lean) proves the unrestricted identities for bases 3, 4 and 5. [Saved searches](verification/powers/) record both conventions separately via status codes.

The [listed-term checker](ListedCover.lean) validates each positive difference by a gcd with a factorial through min(n−1, 2800), where n here denotes the difference. A composite below 2801² has a proper prime factor at most 2800. For exclusions the checker uses [modular filters](PowerCover.lean) followed by packed 53-bit records. Each surviving position must point to a listed term, a unit difference or a checked proper divisor. Lean checks the resulting bitmap against the survivors, so the lookup tree needs no trust.


## Related sequences for future searches

[A067530](https://github.com/oeis/oeisdata/blob/44796b6a021f8a455bdb1e726f06fd8086ba366f/seq/A067/A067530.seq)
asks that every positive difference from a factorial $j!$ with $j>1$ be prime
or 1. The mirrored entry excludes further terms through $6\times10^9$.
The proper-divisor sieve transfers by replacing the power residues with
factorial residues. Near that endpoint there are eleven eligible factorials,
from $2!$ to $12!$. Modulo 2, 3 and 5 the only allowed classes are 1, 1 and 3,
respectively, so every candidate there is 13 modulo 30. Unlike positive powers
modulo an odd prime, factorials eventually strike residue zero as well.
The [factorial verification](verification/factorial/) now supplies those checks.

[A397305](https://github.com/oeis/oeisdata/blob/44796b6a021f8a455bdb1e726f06fd8086ba366f/seq/A397/A397305.seq)
is the all-composite counterpart of A039669. For $n>2$, membership is equivalent
to A397307$(n)=0$ and $n\ne 2^k+1$ for every positive $k$: an eligible positive
difference that is neither prime nor 1 is composite. For
[A398389](https://github.com/oeis/oeisdata/blob/44796b6a021f8a455bdb1e726f06fd8086ba366f/seq/A398/A398389.seq)
the same test on even $n>2$ needs only the zero count, because all eligible
differences are even. [A397306](https://github.com/oeis/oeisdata/blob/44796b6a021f8a455bdb1e726f06fd8086ba366f/seq/A397/A397306.seq)
is the level set A397307$(n)=1$. These give additional checks for
representation-count implementations.
