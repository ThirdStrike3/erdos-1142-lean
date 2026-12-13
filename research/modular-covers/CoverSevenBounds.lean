import CoverSevenSplit
import CoverSevenAnchor3_33
import CoverSevenAnchor4_33
import CoverSevenVariable

namespace ModularCovers

theorem seven_misses_33 {b k : Nat} (hb : b%7 = 3 ∨ b%7 = 5) :
    ¬ ProperWitness b 7 33 k := by
  have table : ∀ a : Fin 7, (a.val = 3 ∨ a.val = 5) →
      check a.val [7] 33 = false := by decide +kernel
  intro hw
  have h := table ⟨b%7, Nat.mod_lt _ (by decide)⟩ hb
  change check (b%7) [7] 33 = false at h
  rw [check_residue_of_properWitness hw] at h
  contradiction

theorem prime23_misses_33 {b k : Nat} (hb : b%23 ∈ [15,20]) :
    ¬ ProperWitness b 23 33 k := by
  have table : ∀ a : Fin 23, a.val ∈ [15,20] → check a.val [23] 33 = false := by decide +kernel
  intro hw
  have h := table ⟨b%23, Nat.mod_lt _ (by decide)⟩ hb
  change check (b%23) [23] 33 = false at h
  rw [check_residue_of_properWitness hw] at h
  contradiction

theorem prime47_misses_33 {b k : Nat} (hb : b%47 ∈ [6,8]) :
    ¬ ProperWitness b 47 33 k := by
  have table : ∀ a : Fin 47, a.val ∈ [6,8] → check a.val [47] 33 = false := by decide +kernel
  intro hw
  have h := table ⟨b%47, Nat.mod_lt _ (by decide)⟩ hb
  change check (b%47) [47] 33 = false at h
  rw [check_residue_of_properWitness hw] at h
  contradiction

theorem cover_misses_33 {b p q : Nat} (hc : Covers b [7,p,q])
    (hb : b%7 = 3 ∨ b%7 = 5) :
    (∃ k, ProperWitness b p 33 k) ∨ (∃ k, ProperWitness b q 33 k) := by
  obtain ⟨d,hd,k,hw⟩ := hc 33 (by decide)
  change ProperWitness b d 33 k at hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl
  · exact (seven_misses_33 hb hw).elim
  · exact Or.inl ⟨k,hw⟩
  · exact Or.inr ⟨k,hw⟩

theorem seven_oriented_variable_or_bounded {b p q k l : Nat} (hc : Covers b [7,p,q])
    (h7 : b%7 = 3 ∨ b%7 = 5)
    (hp : p.Prime) (hq : q.Prime) (hp5 : p ≠ 5) (hp7 : p ≠ 7) (hq5 : q ≠ 5)
    (w3 : ProperWitness b p 3 k) (w4 : ProperWitness b q 4 l) :
    (q = 13 ∧ b%13 ∈ [2,6,7,11] ∧ ∃ k, ProperWitness b p 3 k) ∨
    (p ≤ 23063 ∧ q ≤ 131479) := by
  rcases seven_oriented_cases hc h7 hp hq hp5 hp7 hq5 w3 w4 with
    ⟨hp',hq'⟩ | ⟨hp',hq'⟩ | ⟨rfl,hr⟩ | ⟨rfl,hr⟩ | ⟨rfl,hr⟩
  · right
    simp at hp' hq'
    constructor <;> omega
  · right
    simp at hp' hq'
    constructor <;> omega
  · right
    refine ⟨by decide, ?_⟩
    rcases cover_misses_33 hc h7 with ⟨_,w⟩ | ⟨_,w⟩
    · exact (prime23_misses_33 hr w).elim
    · have hmem := prime_of_joint_4_33 hq w4 w
      simp at hmem
      omega
  · exact Or.inl ⟨rfl,hr,_,w3⟩
  · right
    refine ⟨?_, by decide⟩
    rcases cover_misses_33 hc h7 with ⟨_,w⟩ | ⟨_,w⟩
    · have hmem := prime_of_joint_3_33 hp w3 w
      simp at hmem
      omega
    · exact (prime47_misses_33 hr w).elim

/-- The variable family is the only branch that still permits an
unbounded prime. The numerical bounds refer to primes in anchor order. -/
theorem genuine_seven_without_five_variable_or_bounded {b p q : Nat}
    (hp : p.Prime) (hq : q.Prime) (hp5 : p ≠ 5) (hp7 : p ≠ 7)
    (hq5 : q ≠ 5) (hq7 : q ≠ 7) (hn : NoPairCover b)
    (hc : Covers b [7,p,q]) :
    (b%7 = 3 ∨ b%7 = 5) ∧
    ((b%13 ∈ [2,6,7,11] ∧
       ((q = 13 ∧ ∃ k, ProperWitness b p 3 k) ∨
        (p = 13 ∧ ∃ k, ProperWitness b q 3 k))) ∨
      (p ≤ 23063 ∧ q ≤ 131479) ∨ (q ≤ 23063 ∧ p ≤ 131479)) := by
  have h7 := genuine_seven_without_five_residue hp hq hp5 hq5 hp7 hq7 hn hc
  refine ⟨h7, ?_⟩
  rcases seven_anchors_separate hc h7 hp hq hp5 hq5 with ⟨_,_,w3,w4⟩ | ⟨_,_,w3,w4⟩
  · rcases seven_oriented_variable_or_bounded hc h7 hp hq hp5 hp7 hq5 w3 w4 with
      ⟨he, hr, hw⟩ | h
    · exact Or.inl ⟨hr, Or.inl ⟨he,hw⟩⟩
    · exact Or.inr (Or.inl h)
  · have hs : Covers b [7,q,p] := by
      apply covers_mono _ hc
      intro d hd
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hd ⊢
      tauto
    rcases seven_oriented_variable_or_bounded hs h7 hq hp hq5 hq7 hp5 w3 w4 with
      ⟨he, hr, hw⟩ | h
    · exact Or.inl ⟨hr, Or.inr ⟨he,hw⟩⟩
    · exact Or.inr (Or.inr h)

#print axioms seven_oriented_variable_or_bounded
#print axioms genuine_seven_without_five_variable_or_bounded

end ModularCovers
