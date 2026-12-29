import TransversalCore
import Mathlib.Data.Finset.Card

namespace ModularCovers.Transversal
def Hits (S : Finset Nat) (es : Edges) : Prop :=
  ∀ e ∈ es, ∃ p ∈ e, p ∈ S

theorem pack_sound {S : Finset Nat} {es : Edges} {k : Nat}
    (hit : Hits S es) (sz : S.card ≤ k) (ok : pack k es) : False := by
  induction k generalizing es S with
  | zero =>
    have h := Finset.card_eq_zero.mp (by omega : S.card = 0)
    cases es with
    | nil => simp [pack] at ok
    | cons e es => simpa [h] using hit e (by simp)
  | succ k ih =>
    simp only [pack,Bool.and_eq_true,List.contains_iff_mem] at ok
    obtain ⟨p,hp,hs⟩ := hit _ ok.1
    refine ih (S := S.erase p) ?_ (by rw [Finset.card_erase_of_mem hs]; omega) ok.2
    intro e he
    obtain ⟨mem,dis⟩ := List.mem_filter.mp he
    obtain ⟨q,hq,h⟩ := hit _ mem
    refine ⟨q,hq,Finset.mem_erase.mpr ⟨?_,h⟩⟩
    rintro rfl
    simp at dis
    exact dis _ hq hp

theorem sound {answers es : Edges} {fuel k : Nat} {chosen : List Nat} {S : Finset Nat}
    (ok : verify answers fuel k es chosen) (hit : Hits S es) (sz : S.card ≤ k) :
    ∃ a ∈ answers, ∀ p ∈ a, p ∈ S ∨ p ∈ chosen := by
  induction fuel generalizing es k S chosen with
  | zero => simp [verify] at ok
  | succ fuel ih =>
    rw [verify] at ok
    split at ok
    · obtain ⟨a,ha,h⟩ := List.any_eq_true.mp ok
      exact ⟨a,ha,fun p hp => Or.inr (List.contains_iff_mem.mp (List.all_eq_true.mp h p hp))⟩
    next ne =>
      split at ok
      · next h =>
        simp only [Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem] at h
        rcases h with ((rfl|h)|h)
        · exact (pack_sound hit sz (by simpa [pack] using ne)).elim
        · obtain ⟨p,hp,_⟩ := hit _ h
          simp at hp
        · exact (pack_sound hit sz h).elim
      next =>
        let p := pivot es
        obtain ⟨yes,no⟩ := Bool.and_eq_true_iff.mp ok
        by_cases hp : p ∈ S
        · have hi : Hits (S.erase p) (es.filter fun e => !e.contains p) := by
            intro e he
            obtain ⟨mem,omitted⟩ := List.mem_filter.mp he
            obtain ⟨q,hq,h⟩ := hit _ mem
            refine ⟨q,hq,Finset.mem_erase.mpr ⟨?_,h⟩⟩
            rintro rfl
            simp at omitted
            exact omitted hq
          obtain ⟨a,ha,sub⟩ := ih yes hi (by rw [Finset.card_erase_of_mem hp]; omega)
          refine ⟨a,ha,?_⟩
          intro q hq
          rcases sub _ hq with h|h
          · exact Or.inl (Finset.mem_erase.mp h).2
          · rcases List.mem_cons.mp h with rfl|h
            · exact Or.inl hp
            · exact Or.inr h
        · refine ih no ?_ sz
          intro e he
          obtain ⟨r,hr,rfl⟩ := List.mem_map.mp he
          obtain ⟨q,hq,h⟩ := hit _ hr
          exact ⟨q,List.mem_filter.mpr ⟨hq,bne_iff_ne.mpr (by rintro rfl; contradiction)⟩,h⟩

end ModularCovers.Transversal
