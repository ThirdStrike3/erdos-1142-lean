import CoverSevenNecessary
import CoverSevenAnchor3_9
import CoverSevenAnchor3_15
import CoverSevenAnchor4_9
import CoverSevenAnchor4_15

namespace ModularCovers

private theorem seven_misses_anchors {b j k : Nat}
    (hb : b%7 = 3 ∨ b%7 = 5) (hj : j ∈ [3,4,9,15]) :
    ¬ ProperWitness b 7 j k := by
  have table : ∀ (a : Fin 7) (i : Fin 16), (a.val = 3 ∨ a.val = 5) →
      i.val ∈ [3,4,9,15] → check a.val [7] i.val = false := by decide +kernel
  have hlt : j < 16 := by simp at hj; omega
  intro hw
  have hn := table ⟨b%7, Nat.mod_lt _ (by decide)⟩ ⟨j,hlt⟩ hb hj
  change check (b%7) [7] j = false at hn
  rw [check_residue_of_properWitness hw] at hn
  contradiction

theorem anchor_for_other_prime {b p q j : Nat} (h : Covers b [7,p,q])
    (hb : b%7 = 3 ∨ b%7 = 5) (hj : j ∈ [3,4,9,15]) :
    (∃ k, ProperWitness b p j k) ∨ (∃ k, ProperWitness b q j k) := by
  have jlo : 2 ≤ j := by simp at hj; omega
  obtain ⟨d, hd, k, hw⟩ := h j jlo
  change ProperWitness b d j k at hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl
  · exact (seven_misses_anchors hb hj hw).elim
  · exact Or.inl ⟨k,hw⟩
  · exact Or.inr ⟨k,hw⟩

private theorem anchors_separate {b p k l : Nat} (hp : p.Prime) (hp5 : p ≠ 5)
    (h3 : ProperWitness b p 3 k) : ¬ ProperWitness b p 4 l := by
  intro h4
  rcases shared34 b p h3.1 h3.2.1 h4.1 h4.2.1
    (dvd_difference_of_properWitness h3) (dvd_difference_of_properWitness h4) with h | h
  · exact hp.not_dvd_one (by exact_mod_cast h)
  · exact hp5 ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp (by exact_mod_cast h))

theorem seven_anchors_separate {b p q : Nat} (h : Covers b [7,p,q])
    (hb : b%7 = 3 ∨ b%7 = 5) (hp : p.Prime) (hq : q.Prime)
    (hp5 : p ≠ 5) (hq5 : q ≠ 5) :
    (∃ k l, ProperWitness b p 3 k ∧ ProperWitness b q 4 l) ∨
    (∃ k l, ProperWitness b q 3 k ∧ ProperWitness b p 4 l) := by
  rcases anchor_for_other_prime h hb (j := 3) (by decide) with ⟨k,h3⟩ | ⟨k,h3⟩
  · rcases anchor_for_other_prime h hb (j := 4) (by decide) with ⟨l,h4⟩ | ⟨l,h4⟩
    · exact (anchors_separate hp hp5 h3 h4).elim
    · exact Or.inl ⟨k,l,h3,h4⟩
  · rcases anchor_for_other_prime h hb (j := 4) (by decide) with ⟨l,h4⟩ | ⟨l,h4⟩
    · exact Or.inr ⟨k,l,h3,h4⟩
    · exact (anchors_separate hq hq5 h3 h4).elim

/-- Orienting the primes by the witnesses for exponents 3 and 4 gives
two independent finite restrictions from exponents 9 and 15. -/
theorem seven_oriented_candidate_masks {b p q k l : Nat} (h : Covers b [7,p,q])
    (hb : b%7 = 3 ∨ b%7 = 5) (hp : p.Prime) (hq : q.Prime)
    (h3 : ProperWitness b p 3 k) (h4 : ProperWitness b q 4 l) :
    (p ∈ [2,3,5,7,23] ∨ q ∈ [2,5,11,13,47,61,73,103]) ∧
    (p ∈ [2,5,7,17,23,37,43,97,101,113,137] ∨
      q ∈ [3,5,13,17,23,47,73,89,191,193,233,239,331]) := by
  constructor
  · rcases anchor_for_other_prime h hb (j := 9) (by decide) with ⟨_,hw⟩ | ⟨_,hw⟩
    · exact Or.inl (prime_of_joint_3_9 hp h3 hw)
    · exact Or.inr (prime_of_joint_4_9 hq h4 hw)
  · rcases anchor_for_other_prime h hb (j := 15) (by decide) with ⟨_,hw⟩ | ⟨_,hw⟩
    · exact Or.inl (prime_of_joint_3_15 hp h3 hw)
    · exact Or.inr (prime_of_joint_4_15 hq h4 hw)

#print axioms seven_anchors_separate
#print axioms seven_oriented_candidate_masks


theorem shared_3_9_15 {b p k l m : Nat} (hp : p.Prime)
    (hp5 : p ≠ 5) (hp7 : p ≠ 7) (w3 : ProperWitness b p 3 k)
    (w9 : ProperWitness b p 9 l) (w15 : ProperWitness b p 15 m) :
    p = 23 ∧ b%23 ∈ [15,20] := by
  have c := prime_of_joint_3_9 hp w3 w9
  simp only [List.mem_cons,List.not_mem_nil,or_false] at c
  rcases c with rfl | rfl | rfl | rfl | rfl
  · exact (not_mod_two (by decide) w3.1 w3.2.2.1).elim
  · have table : ∀ a : Fin 3, check a.val [3] 3 = false := by decide +kernel
    have h := table ⟨b%3, Nat.mod_lt _ (by decide)⟩
    change check (b%3) [3] 3 = false at h
    rw [check_residue_of_properWitness w3] at h
    contradiction
  · exact (hp5 rfl).elim
  · exact (hp7 rfl).elim
  · have table : ∀ a : Fin 23, check a.val [23] 3 = true →
        check a.val [23] 9 = true → check a.val [23] 15 = true →
        a.val ∈ [15,20] := by decide +kernel
    exact ⟨rfl, table ⟨b%23, Nat.mod_lt _ (by decide)⟩
      (check_residue_of_properWitness w3) (check_residue_of_properWitness w9)
      (check_residue_of_properWitness w15)⟩

theorem shared_4_9_15 {b p k l m : Nat} (hp : p.Prime) (hp5 : p ≠ 5)
    (w4 : ProperWitness b p 4 k) (w9 : ProperWitness b p 9 l) (w15 : ProperWitness b p 15 m) :
    (p = 13 ∧ b%13 ∈ [2,6,7,11]) ∨ (p = 47 ∧ b%47 ∈ [6,8]) := by
  have c := prime_of_joint_4_9 hp w4 w9
  simp only [List.mem_cons,List.not_mem_nil,or_false] at c
  rcases c with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (not_mod_two (by decide) w4.1 w4.2.2.1).elim
  · exact (hp5 rfl).elim
  · have table : ∀ a : Fin 11, check a.val [11] 4 = true →
        check a.val [11] 9 = true → check a.val [11] 15 = true →
        False := by decide +kernel
    exact (table ⟨b%11, Nat.mod_lt _ (by decide)⟩ (check_residue_of_properWitness w4)
      (check_residue_of_properWitness w9) (check_residue_of_properWitness w15)).elim
  · have table : ∀ a : Fin 13, check a.val [13] 4 = true →
        check a.val [13] 9 = true → check a.val [13] 15 = true →
        a.val ∈ [2,6,7,11] := by decide +kernel
    exact Or.inl ⟨rfl, table ⟨b%13, Nat.mod_lt _ (by decide)⟩ (check_residue_of_properWitness w4)
      (check_residue_of_properWitness w9) (check_residue_of_properWitness w15)⟩
  · have table : ∀ a : Fin 47, check a.val [47] 4 = true →
        check a.val [47] 9 = true → check a.val [47] 15 = true →
        a.val ∈ [6,8] := by decide +kernel
    exact Or.inr ⟨rfl, table ⟨b%47, Nat.mod_lt _ (by decide)⟩ (check_residue_of_properWitness w4)
      (check_residue_of_properWitness w9) (check_residue_of_properWitness w15)⟩
  · have table : ∀ a : Fin 61, check a.val [61] 4 = true →
        check a.val [61] 9 = true → check a.val [61] 15 = true →
        False := by decide +kernel
    exact (table ⟨b%61, Nat.mod_lt _ (by decide)⟩ (check_residue_of_properWitness w4)
      (check_residue_of_properWitness w9) (check_residue_of_properWitness w15)).elim
  · have table : ∀ a : Fin 73, check a.val [73] 4 = true →
        check a.val [73] 9 = true → check a.val [73] 15 = true →
        False := by decide +kernel
    exact (table ⟨b%73, Nat.mod_lt _ (by decide)⟩ (check_residue_of_properWitness w4)
      (check_residue_of_properWitness w9) (check_residue_of_properWitness w15)).elim
  · have table : ∀ a : Fin 103, check a.val [103] 4 = true →
        check a.val [103] 9 = true → check a.val [103] 15 = true →
        False := by decide +kernel
    exact (table ⟨b%103, Nat.mod_lt _ (by decide)⟩ (check_residue_of_properWitness w4)
      (check_residue_of_properWitness w9) (check_residue_of_properWitness w15)).elim

/-- Anchored primes either share extra exponents across the two primes,
or one of three explicit prime/residue cases occurs. -/
theorem seven_oriented_cases {b p q k l : Nat} (h : Covers b [7,p,q])
    (hb : b%7 = 3 ∨ b%7 = 5) (hp : p.Prime) (hq : q.Prime)
    (hp5 : p ≠ 5) (hp7 : p ≠ 7) (hq5 : q ≠ 5)
    (h3 : ProperWitness b p 3 k) (h4 : ProperWitness b q 4 l) :
    (p ∈ [2,3,5,7,23] ∧
      q ∈ [3,5,13,17,23,47,73,89,191,193,233,239,331]) ∨
    (p ∈ [2,5,7,17,23,37,43,97,101,113,137] ∧ q ∈ [2,5,11,13,47,61,73,103]) ∨
    (p = 23 ∧ b%23 ∈ [15,20]) ∨ (q = 13 ∧ b%13 ∈ [2,6,7,11]) ∨
    (q = 47 ∧ b%47 ∈ [6,8]) := by
  rcases anchor_for_other_prime h hb (j := 9) (by decide) with ⟨_,w9⟩ | ⟨_,w9⟩
  · rcases anchor_for_other_prime h hb (j := 15) (by decide) with ⟨_,w15⟩ | ⟨_,w15⟩
    · exact Or.inr (Or.inr (Or.inl (shared_3_9_15 hp hp5 hp7 h3 w9 w15)))
    · exact Or.inl ⟨prime_of_joint_3_9 hp h3 w9, prime_of_joint_4_15 hq h4 w15⟩
  · rcases anchor_for_other_prime h hb (j := 15) (by decide) with ⟨_,w15⟩ | ⟨_,w15⟩
    · exact Or.inr (Or.inl ⟨prime_of_joint_3_15 hp h3 w15, prime_of_joint_4_9 hq h4 w9⟩)
    · exact Or.inr (Or.inr (Or.inr (shared_4_9_15 hq hq5 h4 w9 w15)))

#print axioms seven_oriented_cases

end ModularCovers
