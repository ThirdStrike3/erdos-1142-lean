import Mathlib.Data.Nat.Prime.Basic
import Extension64
import Certificate66
import Certificate77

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
