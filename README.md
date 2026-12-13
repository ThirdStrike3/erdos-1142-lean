# OEIS A067526 and Erdős problem 1142 through $2^{116}$

**Neither list has a further term from 106 through 83,076,749,736,557,242,056,487,941,267,521,536 inclusive.** The Lean theorem [`Erdos1142.classification116`](Proof.lean) proves both lists. Whether a larger term exists remains open in this formalisation.

For each integer $n>2$, consider every difference $n-2^k$ with $k$ a positive integer and $2^k<n$.

| Condition on every difference | Complete list through $2^{116}$ |
| --- | --- |
| [OEIS A067526](https://oeis.org/A067526) allows a prime or 1 | 3, 4, 5, 7, 9, 15, 21, 45, 75, 105 |
| [Erdős problem 1142](https://www.erdosproblems.com/1142) requires a prime | 4, 7, 15, 21, 45, 75, 105 |

The theorem `exact_relation` proves that the two definitions differ only at 3, 5 and 9, without an upper bound.

## Additional bases and counting sequences

[PowerRelations.lean](PowerRelations.lean) proves **without any upper bound** that [A067528](https://oeis.org/A067528) consists of [A100348](https://oeis.org/A100348) together with 5 and 17. For base 3, permitting a difference of 1 adds exactly 4 and 10 to [A067527](https://oeis.org/A067527). For base 5 it adds just 6 to [A067529](https://oeis.org/A067529). These identities leave finiteness open.

**Base 3 is certified through $3^{43}$ inclusive.** [PowerCover.A067527](Ternary.lean) proves the 20 strict terms are exactly

```text
5, 6, 8, 14, 16, 20, 22, 26, 32, 40, 46, 50, 56, 70, 110, 140, 260, 470, 1190, 1330
```

The Lean proof checks small terms through 1,330, then excludes the remaining integers in 37 consecutive bands. [PowerCover.lean](PowerCover.lean) proves the CRT filter and checks explicit proper divisors for sparse surviving bits. [TernarySmall.lean](TernarySmall.lean) proves why trial divisors through 36 suffice in the initial interval.

The table gives inclusive endpoints for the Lean certificates and the independently checked Python searches. Each search starts at $b+1$. The strict and relaxed lists have the same last term in each row.

| Base | Lean-certified endpoint | Independently checked Python endpoint | Strict count | Count allowing 1 | Last term found |
| --- | ---: | ---: | ---: | ---: | ---: |
| 3 | [A067527 and relaxed base 3](Ternary.lean) through $3^{43}$ | $3^{45}=2954312706550833698643$ | 20 | 22 | 1,330 |
| 4 | [A100348 and A067528](https://github.com/ThirdStrike3/erdos-1142-lean/blob/5d73b9ae54ec855606722d9b4d2e143b5cc0384f/Base4.lean) through $4^{18}$ | $4^{18}=68719476736$ | 100 | 102 | 5,833,497 |
| 5 | [A067529 and relaxed base 5](https://github.com/ThirdStrike3/erdos-1142-lean/blob/5d73b9ae54ec855606722d9b4d2e143b5cc0384f/Base5.lean) through $5^{20}$ | $5^{20}=95367431640625$ | 66 | 67 | 7,726,572 |

The base-4 and base-5 Lean certificates are in the linked `listed-powers` revision. For base 3, the interval $(3^{43},3^{45}]$ was checked by the two Python searches.

[RepresentationCounts.lean](RepresentationCounts.lean) proves that for $n\ge 4$, [A397307](https://oeis.org/A397307) attains $\lfloor\log_2(n-2)\rfloor$ exactly at members of A067526. For $105<n\le 2^{116}$ both A397307 and [A109925](https://oeis.org/A109925) are strictly below that quantity. The second count includes exponent zero.

### Reproduce the additional searches

Run the following separately from the Lean verification. Compare the first three outputs line by line with the [saved bands](verification/powers). Each hit is a pair containing the integer and a status, with 2 for strict membership and 1 for relaxed membership only. The last command independently enumerates the full ranges and checks the saved hit lists and endpoints.

```sh
python3 power_search.py 3 45
python3 power_search.py 4 18
python3 power_search.py 5 20
python3 verification/check_powers.py
```

To compare all nine generated base-3 certificates byte for byte, run `python3 generate_ternary.py --check`. Omit `--check` to regenerate. To check only the latest numerical extension and its overlap with the previous run, use `python3 verification/check_ternary_extension.py`.

## Verify the proof on main

Install Git, [Lean via elan](https://lean-lang.org/install/) and Python 3.10 or newer. The project pins Lean and Mathlib to 4.30.0. From a fresh checkout run

```sh
git clone --branch main https://github.com/ThirdStrike3/erdos-1142-lean.git
cd erdos-1142-lean
lake exe cache get Mathlib.Data.Nat.Prime.Basic Mathlib.Data.Nat.ModEq
python3 verify.py --replay
```

On Windows use `python` for `python3`. The cache command is optional. [verify.py](verify.py) runs the Python tests, builds the proof and replays all 104 local modules with Lean's kernel. It defaults to one Lean worker to limit memory use. For a build alone, run `lake build` without Python. The build prints the axioms used by `classification116` — `propext`, `Classical.choice` and `Quot.sound`.

## How the proof works

1. **Find a proper divisor.** If $p>1$, $n>2^k+p$ and $n$ agrees with $2^k$ modulo $p$, then $n-2^k$ is composite. Equality at the threshold would be unsafe. For example, $7-4=3$ is prime.
2. **Force divisibility.** When the first $q-1$ positive powers of 2 cover every nonzero residue modulo a prime $q$, any qualifying $n>2^{q-1}+q$ must be divisible by $q$. [Sieve.lean](Sieve.lean) checks these witnesses. [Certificate.lean](Certificate.lean) combines the forced factors below $2^{44}$.
3. **Check blocks through $2^{77}$.** Write $n=mi$ with $m$ the product of the forced primes. [Segment.lean](Segment.lean) represents possible multipliers $i$ as bits. Each filter clears bits for which a difference has a proper divisor. The six segmented certificates stop each block as soon as its mask is empty. [Extension64.lean](Extension64.lean) and the later certificates handle the changes in $m$, keeping each threshold in the preceding interval.
4. **Split the remaining search into 39 bands.** Above $2^{77}$ the forced product gains factors 83, 101 and 107 just beyond their respective thresholds. The [generator](generate_progression.py) adjusts band endpoints accordingly. [Progression.lean](Progression.lean) and [ProgressionFast.lean](ProgressionFast.lean) use the Chinese remainder theorem to group surviving multipliers into arithmetic progressions. Strided masks then eliminate the remaining possibilities. The last two bands split the work across several modules to bound memory use.
5. **Combine the exclusions.** [Proof.lean](Proof.lean) joins these intervals to the checks for small integers and derives both lists at the inclusive endpoint.

### Why the certificates are smaller

For a filter prime $p$, Lean checks an inverse of the multiplier modulo $p$. It reconstructs forbidden residues from $m^{-1}2^k \bmod p$ and checks that these bits together with the supplied mask cover every residue. The strict threshold is checked separately. This lets the generator omit packed exponents for these filters. The 90 Lean files total 1,596,682 bytes with LF line endings, down 38.3% from the [audited release](https://doi.org/10.5281/zenodo.25125477). This measures source size only.

### Reproduce the certificates

Run `python3 -m unittest -v` for the search and regeneration checks without overwriting files. To rewrite the generated sources, run these scripts from the repository root with Python.

| Scripts | Coverage |
| --- | --- |
| [generate.py](generate.py) | Initial intervals below $2^{44}$ |
| [generate52.py](generate52.py), [generate64.py](generate64.py), [generate66.py](generate66.py), [generate77.py](generate77.py) | Segmented certificates through $2^{77}$ |
| [generate_progression.py](generate_progression.py) | Critical primes and progression certificates through $2^{116}$ |

Python proposes witnesses. Lean checks them using `decide +kernel`. The [research log](RESEARCH_LOG.md) records the experiments and the limitations of the timing comparisons.

## Releases and citation

**[Download or cite the earlier base-2 snapshot on Zenodo](https://doi.org/10.5281/zenodo.25127567)** for [commit `66be43c`](https://github.com/ThirdStrike3/erdos-1142-lean/commit/66be43ca9e68e237b5f3660cae010735b774aefd). To reproduce this snapshot after cloning, run `git switch --detach 66be43c`. All 17 tests passed on Windows. The archive includes checksums and the kernel replay log for the parent commit, whose 90 Lean files are byte-for-byte identical.

The [compact release](https://github.com/ThirdStrike3/erdos-1142-lean/releases/tag/proof-2p116-compact) passed 17 Python tests and kernel replay of all 90 modules. [Zenodo 25127513](https://doi.org/10.5281/zenodo.25127513) contains its source ZIP, [complete replay log](https://zenodo.org/records/25127513/files/erdos-116-compact-replay.log) and SHA-256 checksums. That log covers commit `9773bfd`. For a Windows checkout of that historical tag, use LF line endings and Python UTF-8 mode.

The [Zenodo series](https://doi.org/10.5281/zenodo.25106975) lists published versions. For reproducibility, cite the DOI for the version you used and check out its recorded commit or matching [GitHub tag](https://github.com/ThirdStrike3/erdos-1142-lean/tags). The [earlier replay logs and audit data](https://github.com/ThirdStrike3/erdos-1142-lean/tree/proof-2p116-audited/verification) remain available at the audited tag.

## Background and provenance

The critical-prime method follows [Uchiyama and Yorinaga, *Notes on a conjecture of P. Erdős*, pp. 129–140](https://www.math.okayama-u.ac.jp/mjou/mjou1-46/mjou_pdf/mjou_19/mjou_19_129.pdf). Earlier computations report larger bounds. This project makes no claim to a numerical record or a solution of the unbounded problem.

OpenAI Codex generated the Lean formalisation, search programs, tests and documentation under human direction. See the [research log](RESEARCH_LOG.md) for sources, failed attempts, checks and limitations.
