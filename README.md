# Prime differences from powers in bases 2, 3, 4 and 5

[Findings to check against OEIS](RESULTS.md) · [Research log](RESEARCH_LOG.md) · [GitHub releases](https://github.com/ThirdStrike3/erdos-1142-lean/releases) · [Zenodo versions](https://doi.org/10.5281/zenodo.25106975)

For n > b consider each difference n − b^k with k positive and b^k < n. **Strict** requires a prime. **Relaxed** also permits 1. Each endpoint is inclusive. None of these finite searches settles finiteness.

| OEIS | Definition | Lean through | Search through | Terms | Last found | Proof |
| --- | --- | ---: | ---: | ---: | ---: | --- |
| [A039669](https://oeis.org/A039669) | Base 2 strict | 2^118 | 2^132 | 7 | 105 | [classification118](Proof.lean) |
| [A067526](https://oeis.org/A067526) | Base 2 relaxed | 2^118 | 2^132 | 10 | 105 | [classification118](Proof.lean) |
| [A067527](https://oeis.org/A067527) | Base 3 strict | 3^45 | 3^50 | 20 | 1,330 | [A067527To45](Ternary45.lean) |
| [A100348](https://oeis.org/A100348) | Base 4 strict | 4^18 | 4^18 | 100 | 5,833,497 | [A100348](Base4.lean) |
| [A067528](https://oeis.org/A067528) | Base 4 relaxed | 4^18 | 4^18 | 102 | 5,833,497 | [A067528](Base4.lean) |
| [A067529](https://oeis.org/A067529) | Base 5 strict | 5^20 | 5^20 | 66 | 7,726,572 | [A067529](Base5.lean) |

Two counting sequences have **unbounded** equality tests for n ≥ 4. Write L = floor(log2(n−2)).

| OEIS | Exponents counted | When is the count L? | Proof |
| --- | --- | --- | --- |
| [A397307](https://oeis.org/A397307) | Positive | Exactly at A067526 members in this range | [full_count](RepresentationCounts.lean) |
| [A109925](https://oeis.org/A109925) | Nonnegative | Same inputs with 4 replaced by 6 | [full_count_zero](RepresentationCounts.lean) |

Both counts are strictly below L for 105 < n ≤ 2^118 in Lean. Together with the base 2 search the identities extend this conclusion numerically through 2^132. The [results register](RESULTS.md) explains the exceptional cases and lists the evidence for each sequence.

## Lists and unrestricted relations

| Base | Strict terms or complete table through the Lean endpoint | Extra terms when 1 is allowed, at any height |
| --- | --- | --- |
| 2 | 4, 7, 15, 21, 45, 75, 105 | [3, 5, 9](Proof.lean) |
| 3 | 5, 6, 8, 14, 16, 20, 22, 26, 32, 40, 46, 50, 56, 70, 110, 140, 260, 470, 1190, 1330 | [4, 10](PowerRelations.lean) |
| 4 | [100 terms](Base4Terms.lean) | [5, 17](PowerRelations.lean) |
| 5 | [66 terms](Base5Terms.lean) | [6](PowerRelations.lean) |

## Modular-cover research note

[Version 5 of the paper](https://github.com/ThirdStrike3/erdos-1142-lean/releases/tag/modular-covers-paper-v5) studies fixed prime covers of the candidates `b^j + 1`. It classifies all two-prime covers and genuine three-prime covers. A triple is genuine when no pair covers the same base. There are two variable-prime branches, seven additional types containing 7, and two types avoiding both 5 and 7. Both variable-prime branches give bases whose optimal largest prime is arbitrarily large.

The only minimum sets meeting every genuine triple are {3,5,7} and {5,7,17}. The Lean theorem `genuine_triple_classification` checks the classification for bases admitting no two-prime cover. The lemma `six_witness_forcing` proves necessity given the six intersections. The [companion](research/modular-covers/) includes the manuscript, counterexamples to each witness deletion, and a [full replay of 54 modules](research/modular-covers/v5-companion-replay.log).

## Reproduce the searches and certificates

Follow the [base 2 extension instructions](verification/base2/) for the computation above 2^116. The [base 3 extension](verification/base3/) follows the Python checks through 3^45 and covers the rest through 3^50. Run `python3 generate_listed.py --check` to regenerate the base 4 and 5 Lean sources in memory and check every byte. The [packed checker](ListedCover.lean) verifies both inclusions for each table.

Run the following separately from the Lean verification. Compare the first three outputs line by line with the [saved bands](verification/powers). Each hit is a pair containing the integer and a status, with 2 for strict membership and 1 for relaxed membership only. The last command independently enumerates the full ranges and checks the saved hit lists and endpoints.

```sh
python3 power_search.py 3 45
python3 power_search.py 4 18
python3 power_search.py 5 20
python3 verification/check_powers.py
```

The [base 3 Lean extension](verification/lean-ternary-45.md) documents the gap and both new bands. To compare the eleven generated base-3 certificates byte for byte, run `python3 generate_ternary.py --check`. Omit `--check` to regenerate. To check the earlier base 3 numerical extension through 3^45 and its overlap with the previous run, use `python3 verification/check_ternary_extension.py`.

## Verify the proof on main

Install Git, [Lean via elan](https://lean-lang.org/install/) and Python 3.10 or newer. The project pins Lean and Mathlib to 4.30.0. From a fresh checkout run

```sh
git clone --branch main https://github.com/ThirdStrike3/erdos-1142-lean.git
cd erdos-1142-lean
lake exe cache get Mathlib.Data.Nat.Prime.Basic Mathlib.Data.Nat.ModEq
python3 verify.py --replay
```

On Windows use `python` for `python3`. The cache command is optional. [verify.py](verify.py) runs the Python tests, builds the proof and replays the 150 local modules with Lean's kernel. It starts a fresh process for each module and reports wall time and Linux peak resident memory. By default it replays one module at a time. Set `ERDOS_REPLAY_JOBS=2` to replay two concurrently on a machine with sufficient memory. For a build alone, run `lake build` without Python. The build prints the axioms used by `classification118` — `propext`, `Classical.choice` and `Quot.sound`.

## How the base 2 proof works

1. **Find a proper divisor.** If $p>1$, $n>2^k+p$ and $n$ agrees with $2^k$ modulo $p$, then $n-2^k$ is composite. Equality at the threshold would be unsafe. For example, $7-4=3$ is prime.
2. **Force divisibility.** When the first $q-1$ positive powers of 2 cover every nonzero residue modulo a prime $q$, any qualifying $n>2^{q-1}+q$ must be divisible by $q$. [Sieve.lean](Sieve.lean) checks these witnesses. [Certificate.lean](Certificate.lean) combines the forced factors below $2^{44}$.
3. **Check blocks through $2^{77}$.** Write $n=mi$ with $m$ the product of the forced primes. [Segment.lean](Segment.lean) represents possible multipliers $i$ as bits. Each filter clears bits for which a difference has a proper divisor. The six segmented certificates stop each block as soon as its mask is empty. [Extension64.lean](Extension64.lean) and the later certificates handle the changes in $m$, keeping each threshold in the preceding interval.
4. **Split the remaining search into 39 bands.** Above $2^{77}$ the forced product gains factors 83, 101 and 107 just beyond their respective thresholds. The [generator](generate_progression.py) adjusts band endpoints accordingly. [Progression.lean](Progression.lean) and [ProgressionFast.lean](ProgressionFast.lean) use the Chinese remainder theorem to group surviving multipliers into arithmetic progressions. Strided masks then eliminate the remaining possibilities. The last two bands split the work across several modules to bound memory use.
5. **Combine the exclusions.** [Proof.lean](Proof.lean) joins these intervals to the checks for small integers and derives both lists at the inclusive endpoint.

### Why the certificates are smaller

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

All 28 tests passed, the pinned build succeeded and the kernel replayed all 150 local modules. The inverse-mask and bound changes apply to the early binary certificates. The numerical search still reaches 2^132.

The [software series](https://doi.org/10.5281/zenodo.25106975) and [preprint series](https://doi.org/10.5281/zenodo.25151255) have separate Zenodo records. For the precise source and verification evidence, use the matching release tag. The [base 3 milestone](https://doi.org/10.5281/zenodo.25135451) contains the earlier proof through 3^43.

**[Download or cite the earlier base-2 snapshot on Zenodo](https://doi.org/10.5281/zenodo.25127567)** for [commit `66be43c`](https://github.com/ThirdStrike3/erdos-1142-lean/commit/66be43ca9e68e237b5f3660cae010735b774aefd). To reproduce this snapshot after cloning, run `git switch --detach 66be43c`. All 17 tests passed on Windows. The archive includes checksums and the kernel replay log for the parent commit, whose 90 Lean files are byte-for-byte identical.

The [compact release](https://github.com/ThirdStrike3/erdos-1142-lean/releases/tag/proof-2p116-compact) passed 17 Python tests and kernel replay of all 90 modules. [Zenodo 25127513](https://doi.org/10.5281/zenodo.25127513) contains its source ZIP, [complete replay log](https://zenodo.org/records/25127513/files/erdos-116-compact-replay.log) and SHA-256 checksums. That log covers commit `9773bfd`. For a Windows checkout of that historical tag, use LF line endings and Python UTF-8 mode.

The [Zenodo series](https://doi.org/10.5281/zenodo.25106975) lists published versions. For reproducibility, cite the DOI for the version you used and check out its recorded commit or matching [GitHub tag](https://github.com/ThirdStrike3/erdos-1142-lean/tags). The [earlier replay logs and audit data](https://github.com/ThirdStrike3/erdos-1142-lean/tree/proof-2p116-audited/verification) remain available at the audited tag.

## Background and provenance

The critical-prime method follows [Uchiyama and Yorinaga, *Notes on a conjecture of P. Erdős*, pp. 129–140](https://www.math.okayama-u.ac.jp/mjou/mjou1-46/mjou_pdf/mjou_19/mjou_19_129.pdf). Earlier computations report larger bounds. This project makes no claim to a numerical record or a solution of the unbounded problem.

OpenAI Codex generated the Lean formalisation, search programs, tests and documentation under human direction. See the [research log](RESEARCH_LOG.md) for sources, failed attempts, checks and limitations.
