# How large must a test exponent be?

For any base and any set of at most three primes, a fixed test set must detect a failure whenever the primes do not cover. Its endpoint is its largest exponent. The same bounds hold for proper and weak service.

| Budget | Least attainable endpoint |
| --- | ---: |
| Below 18 | No sufficient set |
| 18 | 1,876,875 |
| 19 | 27,405 |
| 20 or more | 4,125 |

[EndpointOptimal.lean](EndpointOptimal.lean) proves this entire table as `ModularCovers.TestBound.attainable_iff`. The lower direction `endpoint_lower` uses only standard Lean axioms. The converse uses four native evaluations across the three constructions, one shared joint-root check and one branch check per construction. The explicit sets are in the [test table](README.md#optimal-tests-with-unrestricted-exponents).

## Reserving sixteen tests

A row is a base and a list of primes with a certified failure. Every sufficient set must contain an index where that row fails. The first sixteen rows of [EighteenLower.lean](EighteenLower.lean) have pairwise disjoint failure sets. Define F to consist of the chosen tests congruent to 3 modulo 6, excluding 3, 9, 15, 21, 33 and 99. [EndpointRows.lean](EndpointRows.lean) proves that every one of those sixteen rows passes every index in F. Consequently at least sixteen tests lie outside F. This argument allows arbitrary test sets, including ones that omit some of the sixteen indices used in the constructions.

Each additional row below can fail only inside the same residue class with the same six exclusions. The row labels are zero-based indices in the sorted auxiliary list of [minimum.py](minimum.py). The proof needs only the listed examples, so completeness of that enumeration is irrelevant.

| Row | Base | Primes | Certified failure |
| ---: | ---: | --- | ---: |
| 0 | 6394 | 7, 11, 43 | 27 |
| 3 | 14388 | 7, 23, 47 | 39 |
| 4 | 40148 | 7, 23, 193 | 27 |
| 5 | 19358 | 7, 23, 79 | 429 |
| 6 | 27730 | 7, 23, 251 | 4125 |
| 7 | 6015964 | 7, 23, 19381 | 165 |
| 9 | 35444 | 7, 47, 59 | 87 |
| 11 | 66041 | 7, 47, 107 | 39 |
| 13 | 69989 | 7, 47, 167 | 39 |
| 14 | 135131 | 7, 47, 211 | 39 |
| 15 | 174940 | 7, 47, 307 | 39 |

[EndpointData.lean](EndpointData.lean) gives the short exceptional prefixes and periodic residue lists. For each slot the kernel verifies a period d and checks every residue modulo d. If the residue is omitted from the list, a positive inner power through d witnesses service. The prefix is checked directly through a bound at least d. Thus a true failure must satisfy the recorded conditions. Extra residues are harmless. Below, “detect” refers to satisfying these necessary conditions.

## Two remaining tests

Suppose all tests are below 1,876,875. One test x must detect row 6 and a different test y must detect row 4. Indeed row 6 forces x ≡ 11 modulo 22, while row 4 excludes that residue. Rows 5 and 7 also require residue 11, so x must detect both. By rows 5 and 6, x is an odd multiple of both 429 and 4125, hence an odd multiple of 53625.

* Among the 17 possibilities for x, those detecting row 7 detect none of 9, 11, 14 and at most one of 13 and 15.
* Thus y detects 9, 11 and 14. The first forces y ≡ 29 modulo 58. This excludes the exceptions 39, 63 and 81 for row 11, forcing y ≡ 53 modulo 106. Together these exclude every exception for row 14 and force y ≡ 105 modulo 210.
* Hence y is an odd multiple of 161385. Of the six possibilities, any detecting row 4 detects neither 13 nor 15.

One of 13 and 15 is left undetected. The first excluded odd multiple of 53625 is exactly 1,876,875.

## Three remaining tests

Below 27405, the test x detecting row 6 is one of 4125, 12375 and 20625. None detects row 5, so a second test y is needed. It is one of the 32 odd multiples of 429 below 27405. A third test z must detect row 4.

* Checking the three possibilities for x rules out rows 0, 3, 9, 11 and 14. Checking the 32 possibilities for y rules out 3, 9 and 14 and leaves at least one of 0 and 11 undetected.
* Therefore z must detect 3, 9 and 14. Row 9 forces z ≡ 29 modulo 58. The only compatible exception for row 14 is 87. Otherwise z is an odd multiple of 3045.
* Among 87 and the four such multiples below 27405, a test detecting row 3 detects neither 0 nor 11.

Again at least one row is left undetected. [EndpointArithmetic.lean](EndpointArithmetic.lean) proves the congruence restrictions and [EndpointLower.lean](EndpointLower.lean) checks the small lists by kernel reduction. The proof for larger budgets uses the base-27730 example directly.

## Second-largest exponents and forced tests

Fix the largest test at its minimum and minimize the next largest. [EndpointSecond.lean](EndpointSecond.lean) gives exact answers for both service conventions.

| Budget | Largest | Least possible second largest |
| --- | ---: | ---: |
| 18 | 1,876,875 | 13,833 |
| 19 | 27,405 | 22,737 |
| 20 | 4,125 | 1,827 |

For 18 tests the maximum leaves rows 4, 9 and 11 to a single test. Rows 9 and 11 require an odd multiple of 1537. None of the first four detects row 4. The fifth is 13833.

For 19 tests, 27405 leaves rows 5, 6 and 11 undetected. Row 6 requires one of 4125, 12375 or 20625. None detects 5 or 11. Among the 32 candidates for row 5, only 22737 also detects 11. Thus 22737 is compulsory even without minimizing the second exponent. Both arguments are in [EndpointRigidity.lean](EndpointRigidity.lean).

For 20 tests suppose every exponent other than 4125 is at most 1827. Row 6 forces 4125. For the three remaining positions in F the candidate lists are disjoint.

| Row | Candidates |
| ---: | --- |
| 5 | 429, 1287 |
| 9 | 87, 609, 1305, 1479, 1653, 1827 |
| 11 | 39, 63, 81, 477, 795, 1431 |

[EndpointTwenty.lean](EndpointTwenty.lean) adds row 1 at base 10398 with primes 7, 11, 97 and row 12 at base 79201 with primes 7, 47, 137. Their certified failures are 45 and 51. Among the 72 choices above, only (1287, 1827, 39) also detects rows 0, 1, 12 and 14. This forces the four stated tests without claiming uniqueness of the entire 20-element set.

The three lower proofs use only standard axioms. Each matching construction is the corresponding set in the original paper and uses two native evaluations.

## Replay

From the repository root with the pinned Lean toolchain and dependencies, run the first command for just the two new lower bounds or the second for both tables.

```
lake env python research/replay.py EndpointLower
lake env python research/replay.py EndpointSecond
```
