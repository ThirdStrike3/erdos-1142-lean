import FourAll
import FourMenu
import FourReduction

namespace ModularCovers.Four

/-- Avoiding the common five primes forces *both* remaining primes. -/
theorem forced_pair {b : Nat} {ps : List Nat} (len : ps.length = 4) (nd : ps.Nodup)
    (prime : ∀ p ∈ ps, Nat.Prime p) (cover : Covers b ps)
    (avoid : ∀ p ∈ ps, p ∉ core) : 13 ∈ ps ∧ 41 ∈ ps :=
  reduce_four all_checked shortRows noTriple len nd prime cover avoid

/-- Both six-prime sets meet every four-prime cover, even if a smaller
cover exists at the same base. -/
theorem four_meets_both {b : Nat} {ps : List Nat} (len : ps.length = 4) (nd : ps.Nodup)
    (prime : ∀ p ∈ ps, Nat.Prime p) (cover : Covers b ps) :
    (∃ p ∈ ps, p ∈ [3,5,7,13,17,19]) ∧ (∃ p ∈ ps, p ∈ [3,5,7,17,19,41]) := by
  by_cases h : ∃ p ∈ ps, p ∈ core
  · obtain ⟨p,hp,hc⟩ := h
    refine ⟨⟨p,hp,?_⟩,⟨p,hp,?_⟩⟩ <;> simp [core] at hc ⊢ <;> omega
  · obtain ⟨a,c⟩ := forced_pair len nd prime cover (fun p hp hc => h ⟨p,hp,hc⟩)
    exact ⟨⟨13,a,by decide⟩,⟨41,c,by decide⟩⟩

#print axioms forced_pair
#print axioms four_meets_both
end ModularCovers.Four
