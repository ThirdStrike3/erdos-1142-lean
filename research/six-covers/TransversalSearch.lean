import Mathlib.Data.Finset.Card

namespace ModularCovers.Transversal
abbrev Edges := List (List Nat)

def Hits (S : Finset Nat) (es : Edges) : Prop :=
  ∀ e ∈ es, ∃ p ∈ e, p ∈ S

def shortest (es : Edges) : List Nat :=
  es.foldl (fun a b => if b.length < a.length then b else a) (es.headD [])

def pack : Nat → Edges → Bool
  | 0, es => !es.isEmpty
  | k+1, es =>
    let e := shortest es
    es.contains e && pack k (es.filter fun r => !(r.any fun p => e.contains p))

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

/-- Branching heuristic. Correctness does not depend on the choice. -/
def pivot (es : Edges) : Nat := Id.run do
  let mut counts := Array.replicate 1200 0
  let mut best := 0
  let mut score := 0
  for e in es do
    if let [p] := e then return p
    for p in e do
      let n := counts[p]?.getD 0 + 1
      counts := counts.setIfInBounds p n
      if n > score then
        best := p
        score := n
  return best

def verify (answers : Edges) : Nat → Nat → Edges → List Nat → Bool
  | 0, _, _, _ => false
  | fuel+1, k, es, chosen =>
    if es.isEmpty then answers.any fun a => a.all fun p => chosen.contains p
    else if k == 0 || es.contains [] || pack k es then true
    else
      let p := pivot es
      verify answers fuel (k-1) (es.filter fun e => !e.contains p) (p::chosen) &&
      verify answers fuel k (es.map fun e => e.filter fun q => q != p) chosen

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
