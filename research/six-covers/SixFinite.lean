import SieveRules
import SixSearch

namespace ModularCovers.Sieve

set_option maxHeartbeats 200000000 in
theorem checked : run rules codes 5 (Four.bits codes) [] Six.answers := by
  native_decide

#print axioms checked
end ModularCovers.Sieve
