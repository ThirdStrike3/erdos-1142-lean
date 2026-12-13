import CoverSevenMixed
import CoverSevenResidualRows

namespace ModularCovers

set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

def residualExps := [99,39,51,63,87,165,429,4125]

theorem tables23 :
    tablesOK residualExps [(23,15),(23,20)] residualRows4 = true := by decide +kernel

theorem tables47 :
    tablesOK residualExps residualRows3 [(47,6),(47,8)] = true := by decide +kernel

theorem residualExps_ge_two : ∀ j ∈ residualExps, 2 ≤ j := by
  intro j hj
  simp [residualExps] at hj
  omega


#print axioms tables23
#print axioms tables47

end ModularCovers
