import SixRows

namespace ModularCovers.Six

def Universal (S : Set Nat) : Prop :=
  (∀ p ∈ S, Nat.Prime p) ∧
    ∀ b ps, GenuineSix b ps → ∃ p ∈ ps, p ∈ S

end ModularCovers.Six
