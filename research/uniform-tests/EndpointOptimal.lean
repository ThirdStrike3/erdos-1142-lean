import EndpointLower
import TripleCutoff

namespace ModularCovers.TestBound
open Endpoints

/-- At most k exponents, all at most N, testing every base and prime list. -/
def attainable (proper : Bool) (k N : Nat) : Prop :=
  ∃ T : Finset Nat, Sufficient proper T ∧ T.card ≤ k ∧ ∀ j ∈ T, j ≤ N

theorem endpoint_lower {proper : Bool} {k N : Nat} (h : attainable proper k N) :
    18 ≤ k ∧ (k ≤ 18 → 1876875 ≤ N) ∧ (k ≤ 19 → 27405 ≤ N) ∧ 4125 ≤ N := by
  obtain ⟨T,ok,sz,hi⟩ := h
  refine ⟨(eighteen_le ok).trans sz,?_,?_,?_⟩
  · intro b
    obtain ⟨j,hj,le⟩ := lower18 ok (sz.trans b)
    exact le.trans (hi j hj)
  · intro b
    obtain ⟨j,hj,le⟩ := lower19 ok (sz.trans b)
    exact le.trans (hi j hj)
  · obtain ⟨j,hj,le⟩ := endpoint ok
    exact le.trans (hi j hj)

theorem attainable_iff (proper : Bool) (k N : Nat) :
    attainable proper k N ↔
    18 ≤ k ∧ (if k = 18 then 1876875 else if k = 19 then 27405 else 4125) ≤ N := by
  constructor
  · intro h
    obtain ⟨a,b,c,d⟩ := endpoint_lower h
    split_ifs <;> omega
  rintro ⟨lo,hi⟩
  split_ifs at hi with a b
  · obtain ⟨ok,sz,_⟩ := optimal proper
    refine ⟨optimalTests,ok,by omega,fun j hj => ?_⟩
    have lim : ∀ i ∈ tests, i ≤ 1876875 := by decide
    exact (lim j (List.mem_toFinset.mp hj)).trans hi
  · obtain ⟨ok,sz,lim⟩ := nineteen proper
    exact ⟨_,ok,by omega,fun j hj => (lim j (List.mem_toFinset.mp hj)).trans hi⟩
  · obtain ⟨ok,sz,lim⟩ := twenty proper
    exact ⟨_,ok,by omega,fun j hj => (lim j (List.mem_toFinset.mp hj)).trans hi⟩

#print axioms endpoint_lower
#print axioms attainable_iff
end ModularCovers.TestBound
