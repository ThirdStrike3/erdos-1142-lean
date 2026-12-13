import Mathlib.Data.Nat.Prime.Basic
import Extension64
import Certificate66
import Certificate77
import CertificateFrom77
import CertificateFrom78
import CertificateFrom79
import CertificateFrom80
import CertificateFrom81
import CertificateFrom82
import CertificateFrom83
import CertificateFrom84
import CertificateFrom85
import CertificateFrom86
import CertificateFrom87
import CertificateFrom88
import CertificateFrom89
import CertificateFrom90
import CertificateFrom91
import CertificateFrom92
import CertificateFrom93
import CertificateFrom94
import CertificateFrom95
import CertificateFrom96
import CertificateFrom97
import CertificateFrom98
import CertificateFrom99
import CertificateFrom100
import CertificateFrom101
import CertificateFrom102
import CertificateFrom103
import CertificateFrom104
import CertificateFrom105
import CertificateFrom106
import CertificateFrom107
import CertificateFrom108
import CertificateFrom109
import CertificateFrom110
import CertificateFrom111
import CertificateFrom112
import CertificateFrom113
import CertificateFrom114
import CertificateFrom115
import CertificateFrom116
import CertificateFrom117

namespace Erdos1142
open Sieve

/-- OEIS starts at 3. Exponent zero is excluded in both conventions. -/
def A067526 (n : ℕ) : Prop :=
  2 < n ∧ ∀ k : ℕ, 0 < k → 2^k < n → (n - 2^k).Prime ∨ n - 2^k = 1

def Strict (n : ℕ) : Prop :=
  2 < n ∧ ∀ k : ℕ, 0 < k → 2^k < n → (n - 2^k).Prime

theorem weaken {n : ℕ} (h : Strict n) : A067526 n :=
  ⟨h.1, fun k hk hn => Or.inl (h.2 k hk hn)⟩

theorem clear_of_mem {n : ℕ} (h : A067526 n) : Clear n := by
  intro p k hp hk ht eq
  have hd := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq eq)
  rcases h.2 k hk (by omega) with prime | one
  · exact Nat.not_prime_of_dvd_of_lt hd hp (by omega) prime
  · omega

theorem odd {n : ℕ} (h : A067526 n) (hn : 4 < n) : n % 2 = 1 := by
  have := clear_of_mem h 2 1 (by decide) (by decide) hn
  omega

theorem fifteen {n : ℕ} (h : A067526 n) (hn : 21 < n) : 15 ∣ n :=
  dvd15 (clear_of_mem h) hn

private theorem cycle15 (k : ℕ) :
    2^k % 15 = 1 ∨ 2^k % 15 = 2 ∨ 2^k % 15 = 4 ∨ 2^k % 15 = 8 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ, Nat.mul_mod]
    omega

theorem equivalent {n : ℕ} (hn : 21 < n) : A067526 n ↔ Strict n := by
  refine ⟨fun h => ⟨h.1, ?_⟩, weaken⟩
  intro k hk ht
  apply (h.2 k hk ht).resolve_right
  have := Nat.mod_eq_zero_of_dvd (fifteen h hn)
  have := cycle15 k
  omega

theorem exclusion {n : ℕ} (lo : 105 < n) (hi : n < 2^44) : ¬ A067526 n :=
  fun h => exclude (clear_of_mem h) lo hi

theorem strict_exclusion {n : ℕ} (lo : 105 < n) (hi : n < 2^44) : ¬ Strict n :=
  fun h => exclusion lo hi (weaken h)

def small (n : ℕ) (allowOne : Bool) : Bool :=
  decide (2 < n) && (List.range 7).all fun k =>
    decide (0 < k → 2^k < n → (n - 2^k).Prime ∨ (allowOne = true ∧ n - 2^k = 1))

theorem small_spec {n : ℕ} (hn : n ≤ 105) (b : Bool) :
    small n b = true ↔ (2 < n ∧ ∀ k : ℕ, 0 < k → 2^k < n →
      (n - 2^k).Prime ∨ (b = true ∧ n - 2^k = 1)) := by
  simp only [small, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  refine and_congr_right fun _ => ⟨fun h k hk ht => h k ?_ hk ht, fun h k _ => h k⟩
  by_contra! he
  have := Nat.pow_le_pow_right (n:=2) (by decide) he
  omega

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

private theorem table : ∀ i : Fin 106,
    (small i.val true = true ↔ i.val ∈ [3,4,5,7,9,15,21,45,75,105]) ∧
    (small i.val false = true ↔ i.val ∈ [4,7,15,21,45,75,105]) := by
  decide +kernel

theorem classification {n : ℕ} (hi : n < 2^44) :
    (A067526 n ↔ n ∈ [3,4,5,7,9,15,21,45,75,105]) ∧
    (Strict n ↔ n ∈ [4,7,15,21,45,75,105]) := by
  by_cases h : n ≤ 105
  · have t := table ⟨n, by omega⟩
    simpa [small_spec h, A067526, Strict] using t
  · have a := exclusion (by omega : 105 < n) hi
    have b := strict_exclusion (by omega : 105 < n) hi
    simp [a, b]
    omega

theorem exact_relation (n : ℕ) :
    A067526 n ↔ Strict n ∨ n = 3 ∨ n = 5 ∨ n = 9 := by
  by_cases h : 21 < n
  · simp [equivalent h, show n ≠ 3 by omega, show n ≠ 5 by omega, show n ≠ 9 by omega]
  · obtain ⟨a,b⟩ := classification (n:=n) (by omega)
    rw [a, b]
    simp [or_assoc, or_left_comm, or_comm]

theorem exclusion52 {n : ℕ} (lo : 105 < n) (hi : n ≤ 2^52) : ¬ A067526 n :=
  fun h => exclude52 (clear_of_mem h) lo hi

theorem strict_exclusion52 {n : ℕ} (lo : 105 < n) (hi : n ≤ 2^52) : ¬ Strict n :=
  fun h => exclusion52 lo hi (weaken h)

theorem classification52 {n : ℕ} (hi : n ≤ 2^52) :
    (A067526 n ↔ n ∈ [3,4,5,7,9,15,21,45,75,105]) ∧
    (Strict n ↔ n ∈ [4,7,15,21,45,75,105]) := by
  by_cases h : n ≤ 105
  · exact classification (by omega)
  · have a := exclusion52 (by omega : 105 < n) hi
    have b := strict_exclusion52 (by omega : 105 < n) hi
    simp [a, b]
    omega

theorem exclusion64 {n : ℕ} (lo : 105 < n) (hi : n ≤ 2^64) : ¬ A067526 n :=
  fun h => exclude64 (clear_of_mem h) lo hi

theorem strict_exclusion64 {n : ℕ} (lo : 105 < n) (hi : n ≤ 2^64) : ¬ Strict n :=
  fun h => exclusion64 lo hi (weaken h)

theorem classification64 {n : ℕ} (hi : n ≤ 2^64) :
    (A067526 n ↔ n ∈ [3,4,5,7,9,15,21,45,75,105]) ∧
    (Strict n ↔ n ∈ [4,7,15,21,45,75,105]) := by
  by_cases h : n ≤ 105
  · exact classification52 (by omega)
  · have a := exclusion64 (by omega : 105 < n) hi
    have b := strict_exclusion64 (by omega : 105 < n) hi
    simp [a, b]
    omega

/-- The endpoint itself still uses the forced product through 61. -/
theorem exclusion66 {n : ℕ} (lo : 105 < n) (hi : n ≤ 2^66+67) : ¬ A067526 n := by
  intro membership
  by_cases old : n ≤ 2^64
  · exact exclusion64 lo old membership
  have h := clear_of_mem membership
  obtain ⟨i, rfl⟩ := dvd8341388245905 h (by omega)
  exact cover66 i (by omega) (by omega) h

theorem strict_exclusion66 {n : ℕ} (lo : 105 < n) (hi : n ≤ 2^66+67) : ¬ Strict n :=
  fun h => exclusion66 lo hi (weaken h)

theorem classification66 {n : ℕ} (hi : n ≤ 2^66+67) :
    (A067526 n ↔ n ∈ [3,4,5,7,9,15,21,45,75,105]) ∧
    (Strict n ↔ n ∈ [4,7,15,21,45,75,105]) := by
  by_cases h : n ≤ 105
  · exact classification64 (by omega)
  · have a := exclusion66 (by omega : 105 < n) hi
    have b := strict_exclusion66 (by omega : 105 < n) hi
    simp [a, b]
    omega

theorem exclusion77 {n : ℕ} (lo : 105 < n) (hi : n ≤ 2^77) : ¬ A067526 n := by
  intro membership
  by_cases old : n ≤ 2^66+67
  · exact exclusion66 lo old membership
  exact exclude77Band (clear_of_mem membership) (by omega) hi

theorem strict_exclusion77 {n : ℕ} (lo : 105 < n) (hi : n ≤ 2^77) : ¬ Strict n :=
  fun h => exclusion77 lo hi (weaken h)

theorem classification77 {n : ℕ} (hi : n ≤ 2^77) :
    (A067526 n ↔ n ∈ [3,4,5,7,9,15,21,45,75,105]) ∧
    (Strict n ↔ n ∈ [4,7,15,21,45,75,105]) := by
  by_cases h : n ≤ 105
  · exact classification66 (by omega)
  · have a := exclusion77 (by omega : 105 < n) hi
    have b := strict_exclusion77 (by omega : 105 < n) hi
    simp [a, b]
    omega

/-- Contiguous exclusion assembled from the published bound and the adjoining bands. -/
theorem exclusion87 {n : ℕ} (lo : 105 < n) (hi : n ≤ 2^87) : ¬ A067526 n := by
  intro membership
  by_cases old : n ≤ 2^77
  · exact exclusion77 lo old membership
  have clear := clear_of_mem membership
  by_cases upper77 : n ≤ 2^78
  · exact excludeFrom77 clear (by omega) (by omega)
  by_cases upper78 : n ≤ 2^79
  · exact excludeFrom78 clear (by omega) (by omega)
  by_cases upper79 : n ≤ 2^80
  · exact excludeFrom79 clear (by omega) (by omega)
  by_cases upper80 : n ≤ 2^81
  · exact excludeFrom80 clear (by omega) (by omega)
  by_cases upper81 : n ≤ 2^82 + 83
  · exact excludeFrom81 clear (by omega) (by omega)
  by_cases upper82 : n ≤ 2^83
  · exact excludeFrom82 clear (by omega) (by omega)
  by_cases upper83 : n ≤ 2^84
  · exact excludeFrom83 clear (by omega) (by omega)
  by_cases upper84 : n ≤ 2^85
  · exact excludeFrom84 clear (by omega) (by omega)
  by_cases upper85 : n ≤ 2^86
  · exact excludeFrom85 clear (by omega) (by omega)
  exact excludeFrom86 clear (by omega) (by omega)

theorem strict_exclusion87 {n : ℕ} (lo : 105 < n) (hi : n ≤ 2^87) : ¬ Strict n :=
  fun h => exclusion87 lo hi (weaken h)

theorem classification87 {n : ℕ} (hi : n ≤ 2^87) :
    (A067526 n ↔ n ∈ [3,4,5,7,9,15,21,45,75,105]) ∧
    (Strict n ↔ n ∈ [4,7,15,21,45,75,105]) := by
  by_cases h : n ≤ 105
  · exact classification77 (by omega)
  · have a := exclusion87 (by omega : 105 < n) hi
    have b := strict_exclusion87 (by omega : 105 < n) hi
    simp [a, b]
    omega

/-- Contiguous exclusion assembled from the published bound and the adjoining bands. -/
theorem exclusion94 {n : ℕ} (lo : 105 < n) (hi : n ≤ 2^94) : ¬ A067526 n := by
  intro membership
  by_cases old : n ≤ 2^87
  · exact exclusion87 lo old membership
  have clear := clear_of_mem membership
  by_cases upper87 : n ≤ 2^88
  · exact excludeFrom87 clear (by omega) (by omega)
  by_cases upper88 : n ≤ 2^89
  · exact excludeFrom88 clear (by omega) (by omega)
  by_cases upper89 : n ≤ 2^90
  · exact excludeFrom89 clear (by omega) (by omega)
  by_cases upper90 : n ≤ 2^91
  · exact excludeFrom90 clear (by omega) (by omega)
  by_cases upper91 : n ≤ 2^92
  · exact excludeFrom91 clear (by omega) (by omega)
  by_cases upper92 : n ≤ 2^93
  · exact excludeFrom92 clear (by omega) (by omega)
  exact excludeFrom93 clear (by omega) (by omega)

theorem strict_exclusion94 {n : ℕ} (lo : 105 < n) (hi : n ≤ 2^94) : ¬ Strict n :=
  fun h => exclusion94 lo hi (weaken h)

theorem classification94 {n : ℕ} (hi : n ≤ 2^94) :
    (A067526 n ↔ n ∈ [3,4,5,7,9,15,21,45,75,105]) ∧
    (Strict n ↔ n ∈ [4,7,15,21,45,75,105]) := by
  by_cases h : n ≤ 105
  · exact classification77 (by omega)
  · have a := exclusion94 (by omega : 105 < n) hi
    have b := strict_exclusion94 (by omega : 105 < n) hi
    simp [a, b]
    omega

/-- Adjoining progression certificates extend the classification to 2^96. -/
theorem exclusion96 {n : ℕ} (lo : 105 < n) (hi : n ≤ 2^96) : ¬ A067526 n := by
  intro membership
  by_cases previous : n ≤ 2^94
  · exact exclusion94 lo previous membership
  have clear := clear_of_mem membership
  by_cases upper94 : n ≤ 2^95
  · exact excludeFrom94 clear (by omega) (by omega)
  exact excludeFrom95 clear (by omega) (by omega)

theorem strict_exclusion96 {n : ℕ} (lo : 105 < n) (hi : n ≤ 2^96) : ¬ Strict n :=
  fun h => exclusion96 lo hi (weaken h)

theorem classification96 {n : ℕ} (hi : n ≤ 2^96) :
    (A067526 n ↔ n ∈ [3,4,5,7,9,15,21,45,75,105]) ∧
    (Strict n ↔ n ∈ [4,7,15,21,45,75,105]) := by
  by_cases h : n ≤ 105
  · exact classification94 (by omega)
  · have a := exclusion96 (by omega : 105 < n) hi
    have b := strict_exclusion96 (by omega : 105 < n) hi
    simp [a, b]
    omega

/-- Adjoining progression certificates extend the classification to 2^100 + 101. -/
theorem exclusion100 {n : ℕ} (lo : 105 < n) (hi : n ≤ 2^100 + 101) : ¬ A067526 n := by
  intro membership
  by_cases previous : n ≤ 2^96
  · exact exclusion96 lo previous membership
  have clear := clear_of_mem membership
  by_cases upper96 : n ≤ 2^97
  · exact excludeFrom96 clear (by omega) (by omega)
  by_cases upper97 : n ≤ 2^98
  · exact excludeFrom97 clear (by omega) (by omega)
  by_cases upper98 : n ≤ 2^99
  · exact excludeFrom98 clear (by omega) (by omega)
  exact excludeFrom99 clear (by omega) (by omega)

theorem strict_exclusion100 {n : ℕ} (lo : 105 < n) (hi : n ≤ 2^100 + 101) : ¬ Strict n :=
  fun h => exclusion100 lo hi (weaken h)

theorem classification100 {n : ℕ} (hi : n ≤ 2^100 + 101) :
    (A067526 n ↔ n ∈ [3,4,5,7,9,15,21,45,75,105]) ∧
    (Strict n ↔ n ∈ [4,7,15,21,45,75,105]) := by
  by_cases h : n ≤ 105
  · exact classification96 (by omega)
  · have a := exclusion100 (by omega : 105 < n) hi
    have b := strict_exclusion100 (by omega : 105 < n) hi
    simp [a, b]
    omega

/-- Adjoining progression certificates extend the classification to 2^106 + 107. -/
theorem exclusion106 {n : ℕ} (lo : 105 < n) (hi : n ≤ 2^106 + 107) : ¬ A067526 n := by
  intro membership
  by_cases previous : n ≤ 2^100 + 101
  · exact exclusion100 lo previous membership
  have clear := clear_of_mem membership
  by_cases upper100 : n ≤ 2^101
  · exact excludeFrom100 clear (by omega) (by omega)
  by_cases upper101 : n ≤ 2^102
  · exact excludeFrom101 clear (by omega) (by omega)
  by_cases upper102 : n ≤ 2^103
  · exact excludeFrom102 clear (by omega) (by omega)
  by_cases upper103 : n ≤ 2^104
  · exact excludeFrom103 clear (by omega) (by omega)
  by_cases upper104 : n ≤ 2^105
  · exact excludeFrom104 clear (by omega) (by omega)
  exact excludeFrom105 clear (by omega) (by omega)

theorem strict_exclusion106 {n : ℕ} (lo : 105 < n) (hi : n ≤ 2^106 + 107) : ¬ Strict n :=
  fun h => exclusion106 lo hi (weaken h)

theorem classification106 {n : ℕ} (hi : n ≤ 2^106 + 107) :
    (A067526 n ↔ n ∈ [3,4,5,7,9,15,21,45,75,105]) ∧
    (Strict n ↔ n ∈ [4,7,15,21,45,75,105]) := by
  by_cases h : n ≤ 105
  · exact classification100 (by omega)
  · have a := exclusion106 (by omega : 105 < n) hi
    have b := strict_exclusion106 (by omega : 105 < n) hi
    simp [a, b]
    omega

/-- Adjoining progression certificates extend the classification to 2^107. -/
theorem exclusion107 {n : ℕ} (lo : 105 < n) (hi : n ≤ 2^107) : ¬ A067526 n := by
  intro membership
  by_cases previous : n ≤ 2^106 + 107
  · exact exclusion106 lo previous membership
  have clear := clear_of_mem membership
  exact excludeFrom106 clear (by omega) (by omega)

theorem strict_exclusion107 {n : ℕ} (lo : 105 < n) (hi : n ≤ 2^107) : ¬ Strict n :=
  fun h => exclusion107 lo hi (weaken h)

theorem classification107 {n : ℕ} (hi : n ≤ 2^107) :
    (A067526 n ↔ n ∈ [3,4,5,7,9,15,21,45,75,105]) ∧
    (Strict n ↔ n ∈ [4,7,15,21,45,75,105]) := by
  by_cases h : n ≤ 105
  · exact classification106 (by omega)
  · have a := exclusion107 (by omega : 105 < n) hi
    have b := strict_exclusion107 (by omega : 105 < n) hi
    simp [a, b]
    omega

/-- Adjoining progression certificates extend the classification to 2^108. -/
theorem exclusion108 {n : ℕ} (lo : 105 < n) (hi : n ≤ 2^108) : ¬ A067526 n := by
  intro membership
  by_cases previous : n ≤ 2^107
  · exact exclusion107 lo previous membership
  have clear := clear_of_mem membership
  exact excludeFrom107 clear (by omega) (by omega)

theorem strict_exclusion108 {n : ℕ} (lo : 105 < n) (hi : n ≤ 2^108) : ¬ Strict n :=
  fun h => exclusion108 lo hi (weaken h)

theorem classification108 {n : ℕ} (hi : n ≤ 2^108) :
    (A067526 n ↔ n ∈ [3,4,5,7,9,15,21,45,75,105]) ∧
    (Strict n ↔ n ∈ [4,7,15,21,45,75,105]) := by
  by_cases h : n ≤ 105
  · exact classification107 (by omega)
  · have a := exclusion108 (by omega : 105 < n) hi
    have b := strict_exclusion108 (by omega : 105 < n) hi
    simp [a, b]
    omega

/-- Adjoining progression certificates extend the classification to 2^109. -/
theorem exclusion109 {n : ℕ} (lo : 105 < n) (hi : n ≤ 2^109) : ¬ A067526 n := by
  intro membership
  by_cases previous : n ≤ 2^108
  · exact exclusion108 lo previous membership
  have clear := clear_of_mem membership
  exact excludeFrom108 clear (by omega) (by omega)

theorem strict_exclusion109 {n : ℕ} (lo : 105 < n) (hi : n ≤ 2^109) : ¬ Strict n :=
  fun h => exclusion109 lo hi (weaken h)

theorem classification109 {n : ℕ} (hi : n ≤ 2^109) :
    (A067526 n ↔ n ∈ [3,4,5,7,9,15,21,45,75,105]) ∧
    (Strict n ↔ n ∈ [4,7,15,21,45,75,105]) := by
  by_cases h : n ≤ 105
  · exact classification108 (by omega)
  · have a := exclusion109 (by omega : 105 < n) hi
    have b := strict_exclusion109 (by omega : 105 < n) hi
    simp [a, b]
    omega

/-- Adjoining progression certificates extend the classification to 2^114. -/
theorem exclusion114 {n : ℕ} (lo : 105 < n) (hi : n ≤ 2^114) : ¬ A067526 n := by
  intro membership
  by_cases previous : n ≤ 2^109
  · exact exclusion109 lo previous membership
  have clear := clear_of_mem membership
  by_cases upper109 : n ≤ 2^110
  · exact excludeFrom109 clear (by omega) (by omega)
  by_cases upper110 : n ≤ 2^111
  · exact excludeFrom110 clear (by omega) (by omega)
  by_cases upper111 : n ≤ 2^112
  · exact excludeFrom111 clear (by omega) (by omega)
  by_cases upper112 : n ≤ 2^113
  · exact excludeFrom112 clear (by omega) (by omega)
  exact excludeFrom113 clear (by omega) (by omega)

theorem strict_exclusion114 {n : ℕ} (lo : 105 < n) (hi : n ≤ 2^114) : ¬ Strict n :=
  fun h => exclusion114 lo hi (weaken h)

theorem classification114 {n : ℕ} (hi : n ≤ 2^114) :
    (A067526 n ↔ n ∈ [3,4,5,7,9,15,21,45,75,105]) ∧
    (Strict n ↔ n ∈ [4,7,15,21,45,75,105]) := by
  by_cases h : n ≤ 105
  · exact classification109 (by omega)
  · have a := exclusion114 (by omega : 105 < n) hi
    have b := strict_exclusion114 (by omega : 105 < n) hi
    simp [a, b]
    omega

/-- Adjoining progression certificates extend the classification to 2^115. -/
theorem exclusion115 {n : ℕ} (lo : 105 < n) (hi : n ≤ 2^115) : ¬ A067526 n := by
  intro membership
  by_cases previous : n ≤ 2^114
  · exact exclusion114 lo previous membership
  have clear := clear_of_mem membership
  exact excludeFrom114 clear (by omega) (by omega)

theorem strict_exclusion115 {n : ℕ} (lo : 105 < n) (hi : n ≤ 2^115) : ¬ Strict n :=
  fun h => exclusion115 lo hi (weaken h)

theorem classification115 {n : ℕ} (hi : n ≤ 2^115) :
    (A067526 n ↔ n ∈ [3,4,5,7,9,15,21,45,75,105]) ∧
    (Strict n ↔ n ∈ [4,7,15,21,45,75,105]) := by
  by_cases h : n ≤ 105
  · exact classification114 (by omega)
  · have a := exclusion115 (by omega : 105 < n) hi
    have b := strict_exclusion115 (by omega : 105 < n) hi
    simp [a, b]
    omega

/-- Adjoining progression certificates extend the classification to 2^116. -/
theorem exclusion116 {n : ℕ} (lo : 105 < n) (hi : n ≤ 2^116) : ¬ A067526 n := by
  intro membership
  by_cases previous : n ≤ 2^115
  · exact exclusion115 lo previous membership
  have clear := clear_of_mem membership
  exact excludeFrom115 clear (by omega) (by omega)

theorem strict_exclusion116 {n : ℕ} (lo : 105 < n) (hi : n ≤ 2^116) : ¬ Strict n :=
  fun h => exclusion116 lo hi (weaken h)

theorem classification116 {n : ℕ} (hi : n ≤ 2^116) :
    (A067526 n ↔ n ∈ [3,4,5,7,9,15,21,45,75,105]) ∧
    (Strict n ↔ n ∈ [4,7,15,21,45,75,105]) := by
  by_cases h : n ≤ 105
  · exact classification115 (by omega)
  · have a := exclusion116 (by omega : 105 < n) hi
    have b := strict_exclusion116 (by omega : 105 < n) hi
    simp [a, b]
    omega

/-- Adjoining progression certificates extend the classification to 2^117. -/
theorem exclusion117 {n : ℕ} (lo : 105 < n) (hi : n ≤ 2^117) : ¬ A067526 n := by
  intro membership
  by_cases previous : n ≤ 2^116
  · exact exclusion116 lo previous membership
  have clear := clear_of_mem membership
  exact excludeFrom116 clear (by omega) (by omega)

theorem strict_exclusion117 {n : ℕ} (lo : 105 < n) (hi : n ≤ 2^117) : ¬ Strict n :=
  fun h => exclusion117 lo hi (weaken h)

theorem classification117 {n : ℕ} (hi : n ≤ 2^117) :
    (A067526 n ↔ n ∈ [3,4,5,7,9,15,21,45,75,105]) ∧
    (Strict n ↔ n ∈ [4,7,15,21,45,75,105]) := by
  by_cases h : n ≤ 105
  · exact classification116 (by omega)
  · have a := exclusion117 (by omega : 105 < n) hi
    have b := strict_exclusion117 (by omega : 105 < n) hi
    simp [a, b]
    omega

/-- Adjoining progression certificates extend the classification to 2^118. -/
theorem exclusion118 {n : ℕ} (lo : 105 < n) (hi : n ≤ 2^118) : ¬ A067526 n := by
  intro membership
  by_cases previous : n ≤ 2^117
  · exact exclusion117 lo previous membership
  have clear := clear_of_mem membership
  exact excludeFrom117 clear (by omega) (by omega)

theorem strict_exclusion118 {n : ℕ} (lo : 105 < n) (hi : n ≤ 2^118) : ¬ Strict n :=
  fun h => exclusion118 lo hi (weaken h)

theorem classification118 {n : ℕ} (hi : n ≤ 2^118) :
    (A067526 n ↔ n ∈ [3,4,5,7,9,15,21,45,75,105]) ∧
    (Strict n ↔ n ∈ [4,7,15,21,45,75,105]) := by
  by_cases h : n ≤ 105
  · exact classification117 (by omega)
  · have a := exclusion118 (by omega : 105 < n) hi
    have b := strict_exclusion118 (by omega : 105 < n) hi
    simp [a, b]
    omega

#print axioms exclusion118
#print axioms strict_exclusion118
#print axioms classification118
#print axioms exclusion117
#print axioms strict_exclusion117
#print axioms classification117
#print axioms exclusion116
#print axioms strict_exclusion116
#print axioms classification116
#print axioms exclusion115
#print axioms strict_exclusion115
#print axioms classification115
#print axioms exclusion114
#print axioms strict_exclusion114
#print axioms classification114
#print axioms exclusion109
#print axioms strict_exclusion109
#print axioms classification109
#print axioms exclusion108
#print axioms strict_exclusion108
#print axioms classification108
#print axioms exclusion107
#print axioms strict_exclusion107
#print axioms classification107
#print axioms exclusion106
#print axioms strict_exclusion106
#print axioms classification106
#print axioms exclusion100
#print axioms strict_exclusion100
#print axioms classification100
#print axioms exclusion96
#print axioms strict_exclusion96
#print axioms classification96
#print axioms exclusion94
#print axioms strict_exclusion94
#print axioms classification94
#print axioms exclusion87
#print axioms strict_exclusion87
#print axioms classification87
#print axioms exclusion77
#print axioms strict_exclusion77
#print axioms classification77
#print axioms exclusion66
#print axioms strict_exclusion66
#print axioms classification66
#print axioms exclusion64
#print axioms strict_exclusion64
#print axioms classification64
#print axioms exclusion52
#print axioms strict_exclusion52
#print axioms classification52
#print axioms exclusion
#print axioms strict_exclusion
#print axioms exact_relation
#print axioms equivalent
#print axioms classification
end Erdos1142
