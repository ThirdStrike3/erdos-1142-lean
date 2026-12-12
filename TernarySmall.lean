import PowerCover

namespace PowerCover
open PowerRelations

/-- A067527, in increasing order through the checked endpoint. -/
def terms : List Nat :=
  [5,6,8,14,16,20,22,26,32,40,46,50,56,70,110,140,260,470,1190,1330]

private def trial (n : Nat) : Bool :=
  decide (2 ≤ n) && (List.range 37).all fun m =>
    decide (2 ≤ m → m < n → ¬ m ∣ n)

private theorem trial_spec {n : Nat} (hn : n ≤ 1330) : trial n ↔ n.Prime := by
  simp only [trial, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  constructor
  · rintro ⟨lo, test⟩
    by_contra np
    have sq := Nat.minFac_sq_le_self (by omega : 0 < n) np
    have lt : n.minFac < 37 := by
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

private def small (n : Nat) : Bool :=
  decide (3 < n) && (List.range 7).all fun k =>
    if 0 < k ∧ 3^k < n then trial (n-3^k) else true

private theorem spec {n : Nat} (hn : n ≤ 1330) :
    small n = true ↔ Strict 3 n := by
  simp only [small, Strict, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  apply and_congr_right
  intro _
  constructor
  · intro h k hk ht
    have lt : k < 7 := by
      by_contra! he
      have := Nat.pow_le_pow_right (n:=3) (by decide) he
      omega
    have e := h k lt
    rw [if_pos ⟨hk,ht⟩] at e
    exact (trial_spec ((Nat.sub_le n (3^k)).trans hn)).mp e
  · intro h k _
    split
    · rename_i e
      exact (trial_spec ((Nat.sub_le n (3^k)).trans hn)).mpr (h k e.1 e.2)
    · rfl

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private theorem table : (List.range 1331).all (fun n => small n == terms.contains n) := by
  decide +kernel

theorem strict_of_cover {stop n : Nat} (empty : EmptyBand 3 1331 stop) (hi : n < stop) :
    Strict 3 n ↔ n ∈ terms := by
  by_cases h : n ≤ 1330
  · have e := List.all_eq_true.mp table n (List.mem_range.mpr (by omega))
    rw [beq_iff_eq] at e
    rw [← spec h, e, List.contains_iff_mem]
  · constructor
    · intro s
      exact (empty n (by omega) hi ⟨s.1,fun k hk hn => Or.inl (s.2 k hk hn)⟩).elim
    · intro mem
      simp [terms] at mem
      omega

#print axioms strict_of_cover
end PowerCover
