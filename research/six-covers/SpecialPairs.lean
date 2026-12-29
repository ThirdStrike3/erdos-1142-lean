import BoundedPairs

namespace ModularCovers.Six
open AnchorPattern Eliminate

def indices := [2,3,6,18,54,162]

def bigBound : Nat := 2^2048

set_option maxHeartbeats 8000000 in
theorem special_pairs : indices.Pairwise (Bounded bigBound) := by
  have ok : indices.Pairwise (fun i j => boundedCheck bigBound i j = true) := by
    native_decide
  exact ok.imp fun h => bounded_sound h

#print axioms special_pairs
end ModularCovers.Six
