# Prime differences from powers in bases 2, 3, 4 and 5

## Papers and software

| Work | Download and cite | Verification |
| --- | --- | --- |
| Uniform finite tests for modular covers of prime differences · v1, review draft | [Zenodo v1](https://doi.org/10.5281/zenodo.25770728) · [PDF and source](https://github.com/ThirdStrike3/erdos-1142-lean/releases/tag/uniform-tests-v1) | [Lean replay](research/LEAN_LOWER.md) · [Python checks](research/uniform-tests/README.md) |
| Small modular covers for prime differences from powers · v8 | [Zenodo v8](https://doi.org/10.5281/zenodo.25700474) · [GitHub mirror](https://github.com/ThirdStrike3/erdos-1142-lean/releases/tag/modular-covers-paper-v8) | [Three- to five-prime results](research/modular-covers/README.md) |
| Prime differences in bases 2–5 · code v3 | [Zenodo v3](https://doi.org/10.5281/zenodo.25700416) · [GitHub release](https://github.com/ThirdStrike3/erdos-1142-lean/releases/tag/prime-differences-v3) | [Scope of this snapshot](research/UPDATE.md) |

The uniform tests paper is a separate follow-up. It gives the sharp consecutive cutoff 4125 for triples and proves that 18 freely chosen tests suffice and are necessary. Both six-prime minima equal 22 with the same 17 minimizers. The archived v1 proof used seven native checks per classification. Both classifications on main now use [only standard Lean axioms](research/CUT_KERNEL.txt). The [sharp endpoint lower bounds](research/uniform-tests/endpoints.md) for 18, 19 and 20 tests now use only standard Lean axioms. All three matching constructions now use only standard Lean axioms as well. The [second-largest test](research/uniform-tests/endpoints.md#second-largest-exponents-and-forced-tests) is also sharp at each of these budgets.

## Sequence results and research notes

[Two more A067530 terms](verification/factorial/README.md) · 352028148883 and 850717265263, with Lean membership proofs and two searches through 16!.

[All 17 minimum six-prime universal sets and counterexample to the triangular conjecture](research/six-covers/classification.md) · τ(6) = 22 (computer-assisted, 28 December 2026)

[Verified update, 27 December 2026](research/UPDATE.md) · [Findings to check against OEIS](RESULTS.md) · [Research log](RESEARCH_LOG.md) · [GitHub releases](https://github.com/ThirdStrike3/erdos-1142-lean/releases) · [Zenodo versions](https://doi.org/10.5281/zenodo.25106975)

**212,973,348,315 is the next term of both base 4 sequences.** It is A100348(101) and A067528(103). [Lean checks all 18 prime differences](Base4Witness.lean) and [excludes every other addition through 4^19](Base4To19.lean). The previous last listed term was 5,833,497.

For n > b consider each difference n − b^k with k positive and b^k < n. **Strict** requires a prime. **Relaxed** also permits 1. Each endpoint is inclusive. None of these finite searches settles finiteness.

| OEIS | Definition | Lean through | Search through | Terms | Last found | Earlier classification (extensions linked above) |
| --- | --- | ---: | ---: | ---: | ---: | --- |
| [A039669](https://oeis.org/A039669) | Base 2 strict | 332858182446942452135996847705955364 | 2^135 | 7 | 105 | [classification118](Proof.lean) |
| [A067526](https://oeis.org/A067526) | Base 2 relaxed | 332858182446942452135996847705955364 | 2^135 | 10 | 105 | [classification118](Proof.lean) |
| [A067527](https://oeis.org/A067527) | Base 3 strict | 3^45 + 2^61 | 3^52 | 20 | 1,330 | [A067527To45](Ternary45.lean) |
| [A100348](https://oeis.org/A100348) | Base 4 strict | 4^19 + 2^32 | 4^22 | 101 | 212,973,348,315 | [strict_iff](Base4Exact.lean) |
| [A067528](https://oeis.org/A067528) | Base 4 relaxed | 4^19 + 2^32 | 4^22 | 103 | 212,973,348,315 | [relaxed_iff](Base4Exact.lean) |
| [A067529](https://oeis.org/A067529) | Base 5 strict | 5^20 + 2^40 | 5^21 | 66 | 7,726,572 | [A067529](Base5.lean) |

Two counting sequences have **unbounded** equality tests for n ≥ 4. Write L = floor(log2(n−2)).

| OEIS | Exponents counted | When is the count L? | Proof |
| --- | --- | --- | --- |
| [A397307](https://oeis.org/A397307) | Positive | Exactly at A067526 members in this range | [full_count](RepresentationCounts.lean) |
| [A109925](https://oeis.org/A109925) | Nonnegative | Same inputs with 4 replaced by 6 | [full_count_zero](RepresentationCounts.lean) |

Both counts are strictly below L for 105 < n ≤ 2^118 in Lean. Together with the base 2 search the identities extend this conclusion numerically through 2^135. The [results register](RESULTS.md) explains the exceptional cases and lists the evidence for each sequence.

For even inputs, A109925 equals 2 precisely at successors of [Fermat primes](https://oeis.org/A019434). Thus every equal pair counted by [A175956](https://oeis.org/A175956) has common value at most 2. Through $2^{1048576}$, the only starting indices with common value 2 are **6 and 257**. [EvenCounts.lean](EvenCounts.lean) proves these statements using parity and 15 checked proper divisors.

## Lists and unrestricted relations

| Base | Strict terms or complete table through the Lean endpoint | Extra terms when 1 is allowed, at any height |
| --- | --- | --- |
| 2 | 4, 7, 15, 21, 45, 75, 105 | [3, 5, 9](Proof.lean) |
| 3 | 5, 6, 8, 14, 16, 20, 22, 26, 32, 40, 46, 50, 56, 70, 110, 140, 260, 470, 1190, 1330 | [4, 10](PowerRelations.lean) |
| 4 | [First 100](Base4Terms.lean) followed by [212,973,348,315](Base4Exact.lean) | [5, 17](PowerRelations.lean) |
| 5 | [66 terms](Base5Terms.lean) | [6](PowerRelations.lean) |

## Modular-cover research note

[Version 8 of the paper](research/modular-covers/small-modular-covers-proof.pdf) studies fixed prime covers of the candidates `b^j + 1`. It classifies all two-prime covers and genuine three-prime covers. A triple is genuine when no pair covers the same base. There are two variable-prime branches, seven additional types containing 7, and two types avoiding both 5 and 7. Both variable-prime branches give bases whose optimal largest prime is arbitrarily large. [Lean verifies existence and uniqueness on the constructed bases](research/modular-covers/CoverOptimalFamilies.lean). The [v6 abstract correction](research/modular-covers/ERRATUM.md) concerns the bound 23 for three-prime covers avoiding 5 and 7.

The only minimum sets of primes meeting every genuine triple are {3,5,7} and {5,7,17}. The Lean theorem `genuine_triple_classification` checks the classification for bases admitting no two-prime cover. The [minimum_universal_iff theorem](research/modular-covers/CoverOptimalUniversal.lean) proves both directions over arbitrary sets of primes, using the six witness intersections for necessity. The [companion](research/modular-covers/) includes the manuscript, counterexamples to each witness deletion, and a [full replay of 55 modules](research/modular-covers/v6-companion-replay.log).

[Preprint series on Zenodo](https://doi.org/10.5281/zenodo.25151255) includes the manuscript and companion. The separate [four-prime investigation](research/four-covers/) finds minimum size six with two solutions. The [Lean classification](research/four-covers/FourOptimal.lean) uses 42 genuine witness covers and the upper-bound proof. The [uniform bound](research/modular-covers/CoverFiniteUniversal.lean) works at every cover size. For five primes the [Lean classification with native evaluation](research/five-covers/) establishes **τ(5) = 10** with the unique minimum set {3,5,7,11,13,17,19,23,41,59}.

## Reproduce the searches and certificates

The [base 2 pilot](verification/lean-binary-120/) checks a short contiguous interval immediately above 2^118. The full 2^120 formal target remains open.

The [base 4 and 5 extension](verification/higher/) compares two independent searches and includes a standalone prime check. Run `python3 generate_fourth.py --check` for the final base 4 exclusion and follow the [Lucas certificate instructions](verification/higher/PROOF.md) for the new term. See the [final 577 ternary bands](verification/base3/extension52.md) for the search above 3^50.

Follow the [base 2 extension instructions](verification/base2/) for the computation above 2^116. The [base 3 extension](verification/base3/) follows the Python checks through 3^45 and covers the rest through 3^52. Run `python3 generate_listed.py --check` to regenerate the base 4 and 5 Lean sources in memory and check every byte. The [packed checker](ListedCover.lean) verifies both inclusions for each table.

Run the following separately from the Lean verification. Compare the first three outputs line by line with the [saved bands](verification/powers). Each hit is a pair containing the integer and a status, with 2 for strict membership and 1 for relaxed membership only. The last command independently enumerates the full ranges and checks the saved hit lists and endpoints.

```sh
python3 power_search.py 3 45
python3 power_search.py 4 18
python3 power_search.py 5 20
python3 verification/check_powers.py
```

To compare the generated base-3 certificates byte for byte, run `python3 generate_ternary.py --check`. Omit `--check` to regenerate. To check the earlier base 3 numerical extension through 3^45 and its overlap with the previous run, use `python3 verification/check_ternary_extension.py`.

## Verify the proof on main

Install Git, [Lean via elan](https://lean-lang.org/install/) and Python 3.10 or newer. The project pins Lean and Mathlib to 4.30.0. From a fresh checkout run

```sh
git clone --branch main https://github.com/ThirdStrike3/erdos-1142-lean.git
cd erdos-1142-lean
lake exe cache get Mathlib.Data.Nat.Prime.Basic Mathlib.Data.Nat.ModEq Mathlib.NumberTheory.LucasPrimality
python3 verify.py --replay
```

On Windows use `python` for `python3`. The cache command is optional. [verify.py](verify.py) runs the Python tests, builds the proof and replays all local proof modules with Lean's kernel. It starts a fresh process for each module and reports wall time and Linux peak resident memory. By default it replays one module at a time. Set `ERDOS_REPLAY_JOBS=2` to replay two concurrently on a machine with sufficient memory. For a build alone, run `lake build` without Python. The build prints the axioms used by `classification118` — `propext`, `Classical.choice` and `Quot.sound`.

## How the base 2 proof works

1. **Find a proper divisor.** If $p>1$, $n>2^k+p$ and $n$ agrees with $2^k$ modulo $p$, then $n-2^k$ is composite. Equality at the threshold would be unsafe. For example, $7-4=3$ is prime.
2. **Force divisibility.** When the first $q-1$ positive powers of 2 cover every nonzero residue modulo a prime $q$, any qualifying $n>2^{q-1}+q$ must be divisible by $q$. [Sieve.lean](Sieve.lean) checks these witnesses. [Certificate.lean](Certificate.lean) combines the forced factors below $2^{44}$.
3. **Check blocks through $2^{77}$.** Write $n=mi$ with $m$ the product of the forced primes. [Segment.lean](Segment.lean) represents possible multipliers $i$ as bits. Each filter clears bits for which a difference has a proper divisor. The six segmented certificates stop each block as soon as its mask is empty. [Extension64.lean](Extension64.lean) and the later certificates handle the changes in $m$, keeping each threshold in the preceding interval.
4. **Split the remaining search into 39 bands.** Above $2^{77}$ the forced product gains factors 83, 101 and 107 just beyond their respective thresholds. The [generator](generate_progression.py) adjusts band endpoints accordingly. [Progression.lean](Progression.lean) and [ProgressionFast.lean](ProgressionFast.lean) use the Chinese remainder theorem to group surviving multipliers into arithmetic progressions. Strided masks then eliminate the remaining possibilities. The last two bands split the work across several modules to bound memory use.
5. **Combine the exclusions.** [Proof.lean](Proof.lean) joins these intervals to the checks for small integers and derives both lists at the inclusive endpoint.

### Why the certificates are smaller

A [single-run comparison for band 112](verification/audit/profile-112.md) reduced compile time from 641.3 to 390.2 seconds and kernel replay from 418.4 to 298.9 seconds. Source size increased by 255 bytes.

The [early certificate audit](verification/audit/) measures compilation and kernel replay separately. For the seven bands below $2^{44}$, the generator now shares the multiplier bound across filters and uses the same inverse check as the segmented certificates. Median user CPU across three runs of `Certificate` fell from 9.89 to 3.45 seconds for compilation and from 5.06 to 1.23 for replay. These are module timings. The published endpoints are unchanged.

For a filter prime $p$, Lean checks an inverse of the multiplier modulo $p$. It reconstructs forbidden residues from $m^{-1}2^k \bmod p$ and checks that these bits together with the supplied mask cover every residue. The strict threshold is checked separately. This lets the generator omit packed exponents for these filters. The 90 Lean files in the compact base 2 snapshot total 1,596,682 bytes with LF line endings, down 38.3% from the [audited release](https://doi.org/10.5281/zenodo.25125477). This measures source size only.

### Reproduce the certificates

Run `python3 -m unittest -v` for the search and regeneration checks without overwriting files. To rewrite the generated sources, run these scripts from the repository root with Python.

| Scripts | Coverage |
| --- | --- |
| [generate.py](generate.py) | Initial intervals below $2^{44}$ |
| [generate52.py](generate52.py), [generate64.py](generate64.py), [generate66.py](generate66.py), [generate77.py](generate77.py) | Segmented certificates through $2^{77}$ |
| [generate_progression.py](generate_progression.py) | Critical primes and progression certificates through $2^{116}$ |

Python proposes witnesses. Lean checks them using `decide +kernel`. The [research log](RESEARCH_LOG.md) records the experiments and the limitations of the timing comparisons.

## Releases and citation

[Audited release through 2^118](https://github.com/ThirdStrike3/erdos-1142-lean/releases/tag/proof-2p118-audited) · [Full verification log](verification/audit/replay.log) · [150-module profile](verification/audit/modules.csv)

For that earlier release, all 28 tests passed, the pinned build succeeded and the kernel replayed all 150 local modules. The inverse-mask and bound changes apply to the early binary certificates. Its numerical search reached 2^132.

The [software series](https://doi.org/10.5281/zenodo.25106975) and [preprint series](https://doi.org/10.5281/zenodo.25151255) have separate Zenodo records. For the precise source and verification evidence, use the matching release tag. The [base 3 milestone](https://doi.org/10.5281/zenodo.25135451) contains the earlier proof through 3^43.

**[Download or cite the earlier base-2 snapshot on Zenodo](https://doi.org/10.5281/zenodo.25127567)** for [commit `66be43c`](https://github.com/ThirdStrike3/erdos-1142-lean/commit/66be43ca9e68e237b5f3660cae010735b774aefd). To reproduce this snapshot after cloning, run `git switch --detach 66be43c`. All 17 tests passed on Windows. The archive includes checksums and the kernel replay log for the parent commit, whose 90 Lean files are byte-for-byte identical.

The [compact release](https://github.com/ThirdStrike3/erdos-1142-lean/releases/tag/proof-2p116-compact) passed 17 Python tests and kernel replay of all 90 modules. [Zenodo 25127513](https://doi.org/10.5281/zenodo.25127513) contains its source ZIP, [complete replay log](https://zenodo.org/records/25127513/files/erdos-116-compact-replay.log) and SHA-256 checksums. That log covers commit `9773bfd`. For a Windows checkout of that historical tag, use LF line endings and Python UTF-8 mode.

The [Zenodo series](https://doi.org/10.5281/zenodo.25106975) lists published versions. For reproducibility, cite the DOI for the version you used and check out its recorded commit or matching [GitHub tag](https://github.com/ThirdStrike3/erdos-1142-lean/tags). The [earlier replay logs and audit data](https://github.com/ThirdStrike3/erdos-1142-lean/tree/proof-2p116-audited/verification) remain available at the audited tag.

## Background and provenance

The critical-prime method follows [Uchiyama and Yorinaga, *Notes on a conjecture of P. Erdős*, pp. 129–140](https://www.math.okayama-u.ac.jp/mjou/mjou1-46/mjou_pdf/mjou_19/mjou_19_129.pdf). Earlier computations report larger bounds. This project makes no claim to a numerical record or a solution of the unbounded problem.

OpenAI Codex generated the Lean formalisation, search programs, tests and documentation under human direction. See the [research log](RESEARCH_LOG.md) for sources, failed attempts, checks and limitations.
