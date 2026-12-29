import SixDirect
import SixSearch

namespace ModularCovers.Six
open Transversal

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def Listed (S : Set Nat) : Prop :=
  ∃ a ∈ answers, (↑a.toFinset : Set Nat) = S

theorem answer_spec : answers.length = 17 ∧
    (∀ a ∈ answers, a.length = 22 ∧ a.Nodup ∧ ∀ p ∈ a, Nat.Prime p) ∧
    answers.Pairwise (fun a b => ∃ p ∈ a, p ∉ b) := by
  decide +kernel

theorem listed_size {S : Set Nat} (h : Listed S) : S.encard = 22 := by
  obtain ⟨a,ha,rfl⟩ := h
  obtain ⟨size,nd,_⟩ := answer_spec.2.1 _ ha
  rw [Set.encard_coe_eq_coe_finsetCard,List.toFinset_card_of_nodup nd,size]
  rfl

theorem necessary {S : Set Nat} (u : Universal S) (small : S.encard ≤ 22) : Listed S := by
  classical
  have fin : S.Finite := Set.finite_of_encard_le_coe (k := 22) small
  let N := fin.toFinset.toList.sum
  have bound (p : Nat) (hp : p ∈ S) : p ≤ N := by
    have aux (l : List Nat) (h : p ∈ l) : p ≤ l.sum := by
      induction l with
      | nil => simp at h
      | cons x xs ih =>
        rw [List.sum_cons]
        rcases List.mem_cons.mp h with rfl|h
        · omega
        · have := ih h
          omega
    exact aux _ (Finset.mem_toList.mpr (fin.mem_toFinset.mpr hp))
  have h : Hits fin.toFinset fullFamily := by
    intro e he
    obtain ⟨p,hp,mem⟩ : ∃ p ∈ e, p ∈ S := by
      rcases List.mem_append.mp he with a|a
      · exact projected_hits bound u.2 _ a
      · exact special_hits bound u.2 _ a
    exact ⟨p,hp,fin.mem_toFinset.mpr mem⟩
  have bd : fin.toFinset.card ≤ 22 := by
    have a := Set.encard_coe_eq_coe_finsetCard fin.toFinset
    rw [Set.Finite.coe_toFinset] at a
    rw [a] at small
    exact_mod_cast small
  obtain ⟨a,ha,sub⟩ := Transversal.sound classified h bd
  have inc : (↑a.toFinset : Set Nat) ⊆ S := by
    intro p hp
    rcases sub p (List.mem_toFinset.mp hp) with m|m
    · exact fin.mem_toFinset.mp m
    · simp at m
  exact ⟨a,ha,a.toFinset.finite_toSet.eq_of_subset_of_encard_le inc
    (small.trans (listed_size ⟨a,ha,rfl⟩).ge)⟩

theorem twenty_two_le {S : Set Nat} (u : Universal S) : 22 ≤ S.encard := by
  rcases le_total 22 S.encard with h|h
  · exact h
  · exact (listed_size (necessary u h)).ge

#print axioms answer_spec
#print axioms necessary
#print axioms twenty_two_le
end ModularCovers.Six
