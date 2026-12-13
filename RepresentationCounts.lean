import Proof

namespace Erdos1142

/-- The last possible exponent leaves a difference of at least two. -/
def slots (n : Nat) := (n-2).log2

noncomputable def A397307 (n : Nat) :=
  (List.range (slots n)).countP fun j => decide (n - 2^(j+1)).Prime

noncomputable def A109925 (n : Nat) := A397307 n + if (n-1).Prime then 1 else 0

theorem slots_spec {n k : Nat} (hn : 4 ≤ n) :
    k ≤ slots n ↔ 2^k + 2 ≤ n := by
  rw [slots, Nat.le_log2 (by omega)]
  omega

theorem count_bound (n : Nat) : A397307 n ≤ slots n := by
  unfold A397307
  exact List.countP_le_length.trans (by simp)

theorem full_count {n : Nat} (hn : 4 ≤ n) :
    A397307 n = slots n ↔ A067526 n := by
  unfold A397307
  conv => lhs; rhs; rw [← List.length_range (n := slots n)]
  rw [List.countP_eq_length]
  simp only [List.mem_range, decide_eq_true_eq]
  constructor
  · intro h
    refine ⟨by omega, ?_⟩
    rintro (_ | j) hk ht
    · omega
    by_cases e : n - 2^(j+1) = 1
    · exact .inr e
    exact .inl (h j ((slots_spec hn).mpr (by omega)))
  · intro h j hj
    have := (slots_spec (k:=j+1) hn).mp hj
    exact (h.2 (j+1) (by omega) (by omega)).resolve_right (by omega)

private theorem even_count {n : Nat} (hn : 8 ≤ n) (even : 2 ∣ n) :
    A397307 n + 2 ≤ slots n := by
  have p : ¬(n-2).Prime := Nat.not_prime_of_dvd_of_lt
    (show 2 ∣ n-2 by omega) (by decide) (by omega)
  have q : ¬(n-4).Prime := Nat.not_prime_of_dvd_of_lt
    (show 2 ∣ n-4 by omega) (by decide) (by omega)
  have lo : 2 ≤ slots n := (slots_spec (by omega)).mpr (by omega)
  unfold A397307
  generalize slots n = m at *
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases h : 2 ≤ m
    · have prev := ih h
      rw [List.range_succ, List.countP_append]
      have one := List.countP_le_length (l:=[m])
        (p:=fun j => decide (n - 2^(j+1)).Prime)
      simp only [List.length_cons, List.length_nil] at one
      omega
    have : m = 1 := by omega
    subst m
    change List.countP _ [0,1] + 2 ≤ 2
    simp [p, q]

/-- Including exponent zero trades the equality case 4 for 6.
The other equality cases agree for every n, without a search cutoff. -/
theorem full_count_zero {n : Nat} (hn : 4 ≤ n) :
    A109925 n = slots n ↔ (A067526 n ∧ n ≠ 4) ∨ n = 6 := by
  rw [← full_count hn]
  by_cases small : n = 4 ∨ n = 6
  · rcases small with rfl | rfl <;> decide +kernel
  unfold A109925
  split
  · rename_i hp
    have even : 2 ∣ n := by
      by_contra e
      exact Nat.not_prime_of_dvd_of_lt (show 2 ∣ n-1 by omega) (by decide) (by omega) hp
    have := even_count (by omega) even
    omega
  · omega

#print axioms full_count_zero

theorem both_counts {n : Nat} (lo : 105 < n) (hi : n ≤ 2^116) :
    A397307 n < slots n ∧ A109925 n < slots n := by
  have h := Nat.lt_of_le_of_ne (count_bound n)
    (fun eq => exclusion116 lo hi ((full_count (by omega)).mp eq))
  refine ⟨h, ?_⟩
  unfold A109925
  split
  · rename_i hp
    have even : 2 ∣ n := by
      by_contra e
      exact Nat.not_prime_of_dvd_of_lt (show 2 ∣ n-1 by omega) (by decide) (by omega) hp
    have := even_count (by omega) even
    omega
  · omega

#print axioms full_count
#print axioms both_counts
end Erdos1142
