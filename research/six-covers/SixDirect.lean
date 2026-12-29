import SixRows
import TransversalSearch

namespace ModularCovers.Six
open Transversal

def Universal (S : Set Nat) : Prop :=
  (∀ p ∈ S, Nat.Prime p) ∧
    ∀ b ps, GenuineSix b ps → ∃ p ∈ ps, p ∈ S

theorem obstruct : verify [] 60 17 edges [] := by native_decide

theorem eighteen_le {S : Set Nat} (u : Universal S) : 18 ≤ S.encard := by
  classical
  by_contra! small
  have fin : S.Finite := Set.finite_of_encard_le_coe (k := 18) small.le
  have hits : Hits fin.toFinset edges := by
    intro e he
    obtain ⟨b,g⟩ := all_genuine e he
    obtain ⟨p,hp,h⟩ := u.2 b e g
    exact ⟨p,hp,fin.mem_toFinset.mpr h⟩
  have bd : fin.toFinset.card ≤ 17 := by
    have a := Set.encard_coe_eq_coe_finsetCard fin.toFinset
    rw [Set.Finite.coe_toFinset] at a
    rw [a] at small
    have : fin.toFinset.card < 18 := by exact_mod_cast small
    omega
  obtain ⟨a,ha,_⟩ := Transversal.sound obstruct hits bd
  simp at ha

#print axioms eighteen_le
end ModularCovers.Six
