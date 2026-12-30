import EighteenOptimal
import SharpTriple

namespace ModularCovers.TestBound

def coreTests : List Nat := [2,3,4,5,6,7,9,11,13,15,18,21,30,33,78,99]
def tests19 := coreTests ++ [4125,22737,27405]
def tests20 := coreTests ++ [39,1287,1827,4125]

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000
set_option Elab.async false

private theorem checked19 : anchors.all (initial tests19) = true := by decide +kernel

private theorem checked20 : anchors.all (initial tests20) = true := by decide +kernel

#print axioms checked19
#print axioms checked20

theorem nineteen (proper : Bool) : Sufficient proper tests19.toFinset ∧
    tests19.toFinset.card = 19 ∧ ∀ j ∈ tests19, j ≤ 27405 := by
  refine ⟨sufficient_of_check proper checked19 (by decide) (by decide),?_,by decide⟩
  rw [List.toFinset_card_of_nodup (by decide : tests19.Nodup)]
  rfl

theorem twenty (proper : Bool) : Sufficient proper tests20.toFinset ∧
    tests20.toFinset.card = 20 ∧ ∀ j ∈ tests20, j ≤ 4125 := by
  refine ⟨sufficient_of_check proper checked20 (by decide) (by decide),?_,by decide⟩
  rw [List.toFinset_card_of_nodup (by decide : tests20.Nodup)]
  rfl

set_option maxRecDepth 8192 in
theorem endpoint {proper : Bool} {T : Finset Nat} (ok : Sufficient proper T) :
    ∃ j ∈ T, 4125 ≤ j := by
  by_contra! small
  have h := ok Sharp.b (by decide) Sharp.ps (by decide) (by decide) (by decide +kernel)
  have pass : ∀ j ∈ T, 2 ≤ j → Service proper Sharp.b Sharp.ps j := by
    intro j hj lo
    obtain ⟨p,hp,k,hk,l,e,g⟩ := Sharp.coveredBelow j lo (small j hj)
    exact ⟨p,hp,k,hk,l,e,fun _ => g⟩
  obtain ⟨p,hp,k,_,_,e,_⟩ := h pass 4125 (by decide)
  exact Sharp.failure ⟨p,hp,k,e⟩

theorem cutoff_iff (proper : Bool) (N : Nat) :
    Sufficient proper (Finset.range (N+1)) ↔ 4125 ≤ N := by
  constructor
  · intro ok
    obtain ⟨j,hj,lo⟩ := endpoint ok
    exact lo.trans (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  · intro le b hb ps sz nd pr pass
    refine (twenty proper).1 b hb ps sz nd pr ?_
    intro j hj
    exact pass j (Finset.mem_range.mpr (Nat.lt_succ_of_le
      (((twenty proper).2.2 j (List.mem_toFinset.mp hj)).trans le)))

#print axioms endpoint
#print axioms cutoff_iff
#print axioms nineteen
end ModularCovers.TestBound
