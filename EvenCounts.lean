import RepresentationCounts

namespace Erdos1142

private theorem even_difference {n j : Nat} (he : 2 ∣ n)
    (hp : (n - 2^(j+1)).Prime) : n = 2^(j+1) + 2 := by
  have h : 2 ∣ 2^(j+1) := by rw [Nat.pow_succ]; exact Nat.dvd_mul_left _ _
  have d := hp.eq_one_or_self_of_dvd 2 (Nat.dvd_sub he h)
  omega

private theorem at_most_one {n : Nat} (he : 2 ∣ n) (m : Nat) :
    ((List.range m).countP fun j => decide (n - 2^(j+1)).Prime) ≤ 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.countP_append]
    by_cases hp : (n - 2^(m+1)).Prime
    · have z : ((List.range m).countP fun j => decide (n - 2^(j+1)).Prime) = 0 := by
        rw [List.countP_eq_zero]
        intro j hj h
        have eq := even_difference he (of_decide_eq_true h)
        have lt := Nat.pow_lt_pow_right (a:=2) (by decide)
          (Nat.succ_lt_succ (List.mem_range.mp hj))
        have := even_difference he hp
        omega
      simp [z, hp]
    · simpa [hp] using ih

/-- Even members of A397306 are exactly A052548 with exponent at least one. -/
theorem even_positive_count {n : Nat} (he : 2 ∣ n) :
    A397307 n = 1 ↔ ∃ k : Nat, 0 < k ∧ n = 2^k + 2 := by
  have hb : A397307 n ≤ 1 := at_most_one he _
  rw [show A397307 n = 1 ↔ 0 < A397307 n by omega]
  unfold A397307
  rw [List.countP_pos_iff]
  constructor
  · rintro ⟨j, _, h⟩
    exact ⟨j+1, Nat.succ_pos _, even_difference he (of_decide_eq_true h)⟩
  · rintro ⟨_ | j, hk, e⟩
    · omega
    have := Nat.pow_le_pow_right (n:=2) (by decide) hk
    have lo : 4 ≤ n := by rw [Nat.pow_one] at this; omega
    refine ⟨j, List.mem_range.mpr ((slots_spec lo).mpr (by omega)), ?_⟩
    apply decide_eq_true
    rw [show n - 2^(j+1) = 2 by omega]
    decide

/-- Prove the elementary exponent restriction without importing reciprocity. -/
private theorem exponent_pow_two (k : Nat) (hk : 0 < k) (a : Nat) (ha : 1 < a)
    (hp : (a^k+1).Prime) : ∃ t : Nat, k = 2^t := by
  induction k using Nat.strong_induction_on generalizing a with
  | h k ih =>
    by_cases one : k = 1
    · exact ⟨0, by simp [one]⟩
    by_cases even : 2 ∣ k
    · obtain ⟨m,rfl⟩ := even
      rw [Nat.pow_mul] at hp
      obtain ⟨t,ht⟩ := ih m (by omega) (by omega) (a^2)
        (by have := Nat.pow_lt_pow_right ha (show 0 < 2 by decide); simpa using this) hp
      exact ⟨t+1, by rw [ht, Nat.pow_succ, Nat.mul_comm]⟩
    have sq : a^2 ≡ 1 [MOD a+1] := by
      apply Nat.ModEq.symm
      rw [Nat.modEq_iff_dvd' (by have := Nat.pow_lt_pow_right ha (show 0 < 2 by decide); simpa using this.le)]
      refine ⟨a-1, ?_⟩
      rw [Nat.mul_sub, Nat.mul_one, Nat.add_mul, Nat.one_mul, Nat.pow_two]
      omega
    have d : a+1 ∣ a^k+1 := by
      rw [show k = 2*(k/2)+1 by omega, Nat.pow_succ, Nat.pow_mul, ← Nat.modEq_zero_iff_dvd]
      have h := ((sq.pow (k/2)).mul_right a).add_right 1
      rw [Nat.one_pow, Nat.one_mul] at h
      exact h.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _))
    have lt := Nat.pow_lt_pow_right ha (show 1 < k by omega)
    rw [Nat.pow_one] at lt
    exact (Nat.not_prime_of_dvd_of_lt d (by omega) (by omega) hp).elim

theorem even_bound {n : Nat} (he : 2 ∣ n) : A109925 n ≤ 2 := by
  have hb : A397307 n ≤ 1 := at_most_one he _
  unfold A109925
  split <;> omega

/-- On even inputs the value two marks exactly the successors of A019434. -/
theorem even_two_iff {n : Nat} (he : 2 ∣ n) :
    A109925 n = 2 ↔ ∃ t : Nat, n = 2^(2^t : Nat) + 2 ∧ (n-1).Prime := by
  have hb : A397307 n ≤ 1 := at_most_one he _
  constructor
  · intro h
    unfold A109925 at h
    split at h
    · rename_i hp
      obtain ⟨k,hk,e⟩ := (even_positive_count he).mp (by omega)
      obtain ⟨t,rfl⟩ := exponent_pow_two k hk 2 (by decide)
        (by rw [e] at hp; simpa using hp)
      exact ⟨t,e,hp⟩
    · omega
  · rintro ⟨t,e,hp⟩
    have h := (even_positive_count he).mpr ⟨2^t, Nat.pow_pos (by decide), e⟩
    simp [A109925, h, hp]

/-- Every common value in A175956 is at most two. -/
theorem consecutive_bound {n : Nat} (eq : A109925 n = A109925 (n+1)) :
    A109925 n ≤ 2 := by
  by_cases he : 2 ∣ n
  · exact even_bound he
  rw [eq]
  exact even_bound (by omega)

/-- A common value of two forces one endpoint to follow a Fermat prime. -/
theorem consecutive_two {n : Nat} (h : A109925 n = 2) (h' : A109925 (n+1) = 2) :
    ∃ t : Nat, (2^(2^t : Nat)+1).Prime ∧
      (n = 2^(2^t : Nat)+1 ∨ n = 2^(2^t : Nat)+2) := by
  by_cases he : 2 ∣ n
  · obtain ⟨t, e, hp⟩ := (even_two_iff he).mp h
    rw [e] at hp
    exact ⟨t, by simpa using hp, Or.inr e⟩
  · obtain ⟨t, e, hp⟩ := (even_two_iff (n:=n+1) (by omega)).mp h'
    rw [e] at hp
    exact ⟨t, by simpa using hp, Or.inl (by omega)⟩

private def trial (n : Nat) : Bool :=
  decide (2 ≤ n) && (List.range 257).all fun m =>
    decide (2 ≤ m → m < n → ¬ m ∣ n)

private theorem trial_spec {n : Nat} (hn : n ≤ 65539) : trial n ↔ n.Prime := by
  simp only [trial, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  constructor
  · rintro ⟨lo, test⟩
    by_contra np
    have sq := Nat.minFac_sq_le_self (by omega : 0 < n) np
    have lt : n.minFac < 257 := by
      by_contra! big
      have := Nat.pow_le_pow_left big 2
      omega
    have hp := (Nat.minFac_prime (by omega : n ≠ 1)).two_le
    have ne : n.minFac ≠ n := by
      have := Nat.minFac_prime (by omega : n ≠ 1)
      intro e
      rw [e] at this
      exact np this
    exact test n.minFac lt hp (lt_of_le_of_ne (Nat.minFac_le (by omega)) ne) (Nat.minFac_dvd n)
  · intro prime
    exact ⟨prime.two_le, fun m _ => (Nat.prime_def_lt'.mp prime).2 m⟩

private def smallCount (n : Nat) : Nat :=
  ((List.range (slots n)).countP fun j => trial (n - 2^(j+1))) +
    if trial (n-1) then 1 else 0

private theorem smallCount_eq {n : Nat} (hn : n ≤ 65539) :
    A109925 n = smallCount n := by
  have e : (fun j : Nat => decide (n - 2^(j+1)).Prime) =
      (fun j => trial (n - 2^(j+1))) := by
    funext j
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq, trial_spec ((Nat.sub_le n _).trans hn)]
  unfold A109925 A397307 smallCount
  apply congrArg₂ Nat.add
  · exact congrArg (fun f => (List.range (slots n)).countP f) e
  · simp only [trial_spec (by omega : n-1 ≤ 65539)]

/-- Divisors from OEIS A093179. Only proper divisibility is required. -/
private theorem small_fermat {t : Nat} (ht : t < 20) (hp : (2^(2^t : Nat)+1).Prime) :
    t < 5 := by
  by_contra! h
  have cases : t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 ∨ t = 19 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Nat.not_prime_of_dvd_of_lt (show 641 ∣ 2^(2^5 : Nat)+1 by decide +kernel)
      (by decide) (by decide +kernel) hp
  · exact Nat.not_prime_of_dvd_of_lt (show 274177 ∣ 2^(2^6 : Nat)+1 by decide +kernel)
      (by decide) (by decide +kernel) hp
  · exact Nat.not_prime_of_dvd_of_lt (show 59649589127497217 ∣ 2^(2^7 : Nat)+1 by decide +kernel)
      (by decide) (by decide +kernel) hp
  · exact Nat.not_prime_of_dvd_of_lt (show 1238926361552897 ∣ 2^(2^8 : Nat)+1 by decide +kernel)
      (by decide) (by decide +kernel) hp
  · exact Nat.not_prime_of_dvd_of_lt (show 2424833 ∣ 2^(2^9 : Nat)+1 by decide +kernel)
      (by decide) (by decide +kernel) hp
  · exact Nat.not_prime_of_dvd_of_lt (show 45592577 ∣ 2^(2^10 : Nat)+1 by decide +kernel)
      (by decide) (by decide +kernel) hp
  · exact Nat.not_prime_of_dvd_of_lt (show 319489 ∣ 2^(2^11 : Nat)+1 by decide +kernel)
      (by decide) (by decide +kernel) hp
  · exact Nat.not_prime_of_dvd_of_lt (show 114689 ∣ 2^(2^12 : Nat)+1 by decide +kernel)
      (by decide) (by decide +kernel) hp
  · exact Nat.not_prime_of_dvd_of_lt (show 2710954639361 ∣ 2^(2^13 : Nat)+1 by decide +kernel)
      (by decide) (by decide +kernel) hp
  · exact Nat.not_prime_of_dvd_of_lt (show 116928085873074369829035993834596371340386703423373313 ∣ 2^(2^14 : Nat)+1 by decide +kernel)
      (by decide) (by decide +kernel) hp
  · exact Nat.not_prime_of_dvd_of_lt (show 1214251009 ∣ 2^(2^15 : Nat)+1 by decide +kernel)
      (by decide) (by decide +kernel) hp
  · exact Nat.not_prime_of_dvd_of_lt (show 825753601 ∣ 2^(2^16 : Nat)+1 by decide +kernel)
      (by decide) (by decide +kernel) hp
  · exact Nat.not_prime_of_dvd_of_lt (show 31065037602817 ∣ 2^(2^17 : Nat)+1 by decide +kernel)
      (by decide) (by decide +kernel) hp
  · exact Nat.not_prime_of_dvd_of_lt (show 13631489 ∣ 2^(2^18 : Nat)+1 by decide +kernel)
      (by decide) (by decide +kernel) hp
  · exact Nat.not_prime_of_dvd_of_lt (show 70525124609 ∣ 2^(2^19 : Nat)+1 by decide +kernel)
      (by decide) (by decide +kernel) hp

def evenLimit : Nat := 2^1048576

/-- For this cutoff only the five small Fermat primes can contribute. -/
theorem even_two_list {n : Nat} (he : 2 ∣ n) (hi : n ≤ evenLimit + 1) :
    A109925 n = 2 ↔ n ∈ [4,6,18,258,65538] := by
  constructor
  · intro h
    obtain ⟨t,e,hp⟩ := (even_two_iff he).mp h
    have small : t < 20 := by
      by_contra! big
      have le := Nat.pow_le_pow_right (n:=2) (by decide) big
      have := Nat.pow_le_pow_right (n:=2) (by decide) le
      change evenLimit ≤ 2^(2^t : Nat) at this
      omega
    rw [e] at hp
    have := small_fermat small (by simpa using hp)
    have cases : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl <;> subst n <;> decide +kernel
  · intro h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;>
      rw [smallCount_eq (by decide)] <;> decide +kernel

theorem consecutive_two_list {n : Nat} (hi : n ≤ evenLimit) :
    (A109925 n = 2 ∧ A109925 (n+1) = 2) ↔ n = 6 ∨ n = 257 := by
  constructor
  · rintro ⟨h,h'⟩
    have cases : n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 17 ∨ n = 18 ∨
        n = 257 ∨ n = 258 ∨ n = 65537 ∨ n = 65538 := by
      by_cases he : 2 ∣ n
      · have m := (even_two_list he (by omega)).mp h
        simp only [List.mem_cons, List.not_mem_nil, or_false] at m
        omega
      · have m := (even_two_list (n:=n+1) (by omega) (by omega)).mp h'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at m
        omega
    clear hi
    revert h h'
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rw [smallCount_eq (by decide), smallCount_eq (by decide)] <;> decide +kernel
  · rintro (rfl | rfl) <;> rw [smallCount_eq (by decide), smallCount_eq (by decide)] <;> decide +kernel

#print axioms consecutive_two_list
#print axioms even_two_list

#print axioms consecutive_two
#print axioms even_positive_count
#print axioms even_two_iff
#print axioms consecutive_bound
end Erdos1142
