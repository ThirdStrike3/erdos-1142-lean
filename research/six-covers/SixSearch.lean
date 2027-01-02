import CutLast
namespace ModularCovers.Six
set_option maxHeartbeats 0
set_option maxRecDepth 24000
set_option Elab.async false


theorem classified {S : Finset Nat} (h : Transversal.Hits S fullFamily) (size : S.card ≤ 22) :
    ∃ a ∈ answers, ∀ p ∈ a, p ∈ S := by
  have root : Cut.Proved answers book (22,0,0) :=
    level11Part0.proof _ (by decide +kernel)
  exact root (S := S) (R := S) (Cut.index_ok book_ok h)
    (by simp) (by simp) size (fun _ hp _ => hp)

#print axioms classified

end ModularCovers.Six
