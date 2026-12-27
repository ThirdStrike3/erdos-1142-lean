import FourLower
import FourUpper

namespace ModularCovers.Four

/-- Minimality compares arbitrary prime sets, including infinite ones. -/
def MinimumUniversal (S : Set Nat) : Prop :=
  Universal S ∧ ∀ T : Set Nat, Universal T → S.encard ≤ T.encard

theorem first_universal : Universal {3,5,7,13,17,19} := by
  constructor
  · intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · rintro b ps ⟨_,len,nd,pr,cov,_⟩
    simpa using (four_meets_both len nd pr cov).1

theorem second_universal : Universal {3,5,7,17,19,41} := by
  constructor
  · intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · rintro b ps ⟨_,len,nd,pr,cov,_⟩
    simpa using (four_meets_both len nd pr cov).2

theorem minimum_universal_iff (S : Set Nat) :
    MinimumUniversal S ↔ S = {3,5,7,13,17,19} ∨ S = {3,5,7,17,19,41} := by
  have h₁ : ({3,5,7,13,17,19} : Set Nat).encard = 6 := by
    simp [Set.encard_insert_of_notMem] <;> decide
  have h₂ : ({3,5,7,17,19,41} : Set Nat).encard = 6 := by
    simp [Set.encard_insert_of_notMem] <;> decide
  constructor
  · rintro ⟨u,least⟩
    exact candidates u ((least _ first_universal).trans h₁.le)
  · rintro (rfl | rfl)
    · exact ⟨first_universal, fun _ ht => h₁.le.trans (six_le ht)⟩
    · exact ⟨second_universal, fun _ ht => h₂.le.trans (six_le ht)⟩

#print axioms minimum_universal_iff
end ModularCovers.Four
