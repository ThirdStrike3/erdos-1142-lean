import FiveUpper
import FiveRows

namespace ModularCovers.Five

def Universal (S : Set Nat) : Prop :=
  (∀ p ∈ S, Nat.Prime p) ∧
  ∀ b ps, GenuineFive b ps → ∃ p ∈ ps, p ∈ S

def MinimumUniversal (S : Set Nat) : Prop :=
  Universal S ∧ ∀ T : Set Nat, Universal T → S.encard ≤ T.encard

def solution : Set Nat := {3,5,7,11,13,17,19,23,41,59}

theorem solution_size : solution.encard = 10 := by
  simp [solution, Set.encard_insert_of_notMem]
  decide

theorem solution_universal : Universal solution := by
  constructor
  · intro p hp
    simp [solution] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  · rintro b ps ⟨_,len,_,pr,cov,_⟩
    obtain ⟨p,hp,mem⟩ := five_meets len.le pr cov
    exact ⟨p,hp,by simpa [solution,wanted] using mem⟩

theorem unique_small {S : Set Nat} (u : Universal S) (bound : S.encard ≤ 10) :
    S = solution := by
  classical
  let f := fun p => decide (p ∈ S)
  have hits : ∀ e ∈ edges, ∃ p ∈ e, f p = true := by
    intro e he
    obtain ⟨b,gen⟩ := all_genuine e he
    obtain ⟨p,hp,h⟩ := u.2 b e gen
    exact ⟨p,hp,decide_eq_true h⟩
  have budget : support.countP f ≤ 10 := by
    have nd : support.Nodup := by decide
    have inc : (↑(support.filter f).toFinset : Set Nat) ⊆ S := by
      intro p hp
      exact of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hp)).2
    have h := (Set.encard_le_encard inc).trans bound
    rw [Set.encard_coe_eq_coe_finsetCard, List.toFinset_card_of_nodup (nd.filter f)] at h
    rw [List.countP_eq_length_filter]
    exact_mod_cast h
  have inc : solution ⊆ S := by
    intro p hp
    exact of_decide_eq_true (forced f hits budget p (by simpa [target,solution] using hp))
  have fin : solution.Finite := by simp [solution]
  exact (fin.eq_of_subset_of_encard_le inc (bound.trans solution_size.ge)).symm

theorem ten_le {S : Set Nat} (u : Universal S) : 10 ≤ S.encard := by
  rcases le_total 10 S.encard with h|h
  · exact h
  · rw [unique_small u h,solution_size]

theorem minimum_universal_iff (S : Set Nat) :
    MinimumUniversal S ↔ S = {3,5,7,11,13,17,19,23,41,59} := by
  constructor
  · rintro ⟨u,least⟩
    exact unique_small u ((least _ solution_universal).trans solution_size.le)
  · intro h
    change S = solution at h
    rw [h]
    exact ⟨solution_universal,fun _ u => solution_size.le.trans (ten_le u)⟩

#print axioms minimum_universal_iff
end ModularCovers.Five
