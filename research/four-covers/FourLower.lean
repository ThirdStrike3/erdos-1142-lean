import FourRows

namespace ModularCovers.Four

def first : Finset Nat := {3,5,7,13,17,19}
def second : Finset Nat := {3,5,7,17,19,41}

private def rest (p : Nat) (es : List (List Nat)) :=
  es.filter (fun e => decide (p ∉ e))

/-- Branch on each possible hit of the first remaining edge. No restriction
on the ambient set is needed, even when it contains primes outside the rows. -/
private def search : Nat → List Nat → List (List Nat) → Bool
  | 0, xs, [] => decide (xs.toFinset = first ∨ xs.toFinset = second)
  | 0, _, _::_ => true
  | _+1, _, [] => false
  | n+1, xs, e::es => e.all fun p => search n (p::xs) (rest p es)

private theorem exact_size {S : Set Nat} {xs : List Nat}
    (hs : S.encard ≤ 6) (sub : ∀ p ∈ xs, p ∈ S) (nd : xs.Nodup)
    (len : xs.length = 6) : S = ↑xs.toFinset := by
  have inc : (↑xs.toFinset : Set Nat) ⊆ S := by
    intro p hp
    exact sub p (by simpa using hp)
  apply Eq.symm
  apply xs.toFinset.finite_toSet.eq_of_subset_of_encard_le inc
  rw [Set.encard_coe_eq_coe_finsetCard, List.toFinset_card_of_nodup nd, len]
  simpa using hs

private theorem force {S : Set Nat} (hs : S.encard ≤ 6) (n : Nat)
    (xs : List Nat) (es : List (List Nat))
    (sub : ∀ p ∈ xs, p ∈ S) (nd : xs.Nodup) (len : xs.length + n = 6)
    (hits : ∀ e ∈ es, ∃ p ∈ e, p ∈ S)
    (fresh : ∀ e ∈ es, ∀ p ∈ e, p ∉ xs)
    (ok : search n xs es) : S = ↑first ∨ S = ↑second := by
  induction n generalizing xs es with
  | zero =>
    have eq := exact_size hs sub nd (by omega)
    cases es with
    | nil =>
      rw [search, decide_eq_true_eq] at ok
      rw [eq]
      exact ok.imp (congrArg _) (congrArg _)
    | cons e es =>
      obtain ⟨p,hp,hS⟩ := hits e (by simp)
      rw [eq] at hS
      exact (fresh e (by simp) p hp (by simpa using hS)).elim
  | succ n ih =>
    cases es with
    | nil => simp [search] at ok
    | cons e es =>
      obtain ⟨p,hp,hS⟩ := hits e (by simp)
      rw [search, List.all_eq_true] at ok
      refine ih (p::xs) (rest p es) ?_ (List.nodup_cons.mpr
        ⟨fresh e (by simp) p hp,nd⟩) (by simp; omega) ?_ ?_ (ok p hp)
      · simpa using And.intro hS sub
      · intro f hf
        exact hits f (List.mem_cons_of_mem _ (List.mem_filter.mp hf).1)
      · intro f hf q hq
        obtain ⟨hmem,miss⟩ := List.mem_filter.mp hf
        have ne : q ≠ p := by
          rintro rfl
          exact of_decide_eq_true miss hq
        simp only [List.mem_cons]
        exact not_or.mpr ⟨ne, fresh f (List.mem_cons_of_mem _ hmem) q hq⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked : search 6 [] rows := by decide +kernel

theorem candidates {S : Set Nat} (u : Universal S) (hs : S.encard ≤ 6) :
    S = {3,5,7,13,17,19} ∨ S = {3,5,7,17,19,41} := by
  have hits : ∀ e ∈ rows, ∃ p ∈ e, p ∈ S := by
    intro e he
    obtain ⟨b,hb⟩ := all_rows e he
    exact u.2 b e hb
  simpa [first, second] using
    force hs 6 [] rows (by simp) (by simp) rfl hits (by simp) checked

theorem six_le {S : Set Nat} (u : Universal S) : 6 ≤ S.encard := by
  by_contra! h
  rcases candidates u h.le with rfl | rfl <;>
    simp [Set.encard_insert_of_notMem] at h <;> exact absurd h (by decide +kernel)

#print axioms candidates
#print axioms six_le

end ModularCovers.Four
