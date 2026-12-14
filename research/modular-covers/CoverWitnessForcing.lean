import Std

namespace ModularCovers

/-- The three elements are listed in increasing order. No primality
assumption is needed for the finite transversal argument. -/
def meetsRow (x y z a b c : Nat) : Prop :=
  x = a ∨ y = a ∨ z = a ∨ x = b ∨ y = b ∨ z = b ∨ x = c ∨ y = c ∨ z = c

theorem six_witness_forcing {x y z : Nat} (xy : x < y) (yz : y < z)
    (a : meetsRow x y z 3 17 23) (b : meetsRow x y z 5 11 31)
    (c : meetsRow x y z 7 13 19) (d : meetsRow x y z 7 23 29)
    (e : meetsRow x y z 3 17 41) (f : meetsRow x y z 5 13 19) :
    (x = 3 ∧ y = 5 ∧ z = 7) ∨ (x = 5 ∧ y = 7 ∧ z = 17) := by
  unfold meetsRow at *
  have first : x = 3 ∨ y = 3 ∨ z = 3 ∨ x = 17 ∨ y = 17 ∨ z = 17 := by
    clear d f
    grind (splits := 40)
  clear a e
  have seven : x = 7 ∨ y = 7 ∨ z = 7 := by
    clear f
    grind (splits := 40)
  clear c d
  grind (splits := 40)

#print axioms six_witness_forcing
end ModularCovers
