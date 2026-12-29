import Mathlib.Data.Finset.Card
import PeriodicSlots

namespace ModularCovers.TestBound
open Periodic

/-- A fixed list of exponents tests either weak or proper service. -/
def Service (proper : Bool) (b : Nat) (ps : List Nat) (j : Nat) : Prop :=
  ∃ p ∈ ps, ∃ k, 0 < k ∧ k < j ∧ (b^j+1)%p = b^k%p ∧
    (proper = true → 1 < p ∧ p < b^j+1-b^k)

def Sufficient (proper : Bool) (T : Finset Nat) : Prop :=
  ∀ b : Nat, 2 ≤ b → ∀ ps : List Nat, ps.length ≤ 3 → ps.Nodup →
    (∀ p ∈ ps, Nat.Prime p) →
    (∀ j ∈ T, 2 ≤ j → Service proper b ps j) →
    ∀ j, 2 ≤ j → Service proper b ps j

abbrev Row := Nat × List Nat × Nat

def rows : List Row := [(1302, [13, 17, 5], 2),
    (171, [7, 13], 3),
    (1795, [17, 11, 7], 4),
    (860, [17, 11, 3], 5),
    (1252, [17, 5, 13], 6),
    (4532, [17, 29, 7], 9),
    (674, [3, 17, 7], 11),
    (2288, [3, 17, 23], 13),
    (8592, [29, 23, 7], 15),
    (26561, [7, 61, 43], 21),
    (3917, [13, 5, 41], 30),
    (4161, [7, 11, 37], 33),
    (31594, [7, 23, 193], 99),
    (5282, [5, 71, 13], 18),
    (11002, [13, 5, 97], 42),
    (653, [7, 23, 3], 7),
    (14388, [7, 23, 47], 39),
    (19358, [7, 23, 79], 429)]

def data (r : Row) := r.2.1.map fun p => (r.1%p,p)

def Good (r : Row) : Prop :=
  3 ≤ r.1 ∧ r.2.1.length ≤ 3 ∧ r.2.1.Nodup ∧
  (∀ p ∈ r.2.1, Nat.Prime p ∧ p < r.1) ∧ 2 ≤ r.2.2 ∧
  (data r).any (fun s => test s r.2.2) = false

private theorem equivHit (b p j : Nat) : Hit (b%p,p) j ↔
    ∃ k, 0 < k ∧ k < j ∧ b^j+1 ≡ b^k [MOD p] := by
  have e := Nat.mod_modEq b p
  constructor
  · rintro ⟨k,hk,lt,h⟩
    exact ⟨k,hk,lt,((e.pow j).symm.add_right 1).trans (h.trans (e.pow k))⟩
  · rintro ⟨k,hk,lt,h⟩
    exact ⟨k,hk,lt,((e.pow j).add_right 1).trans (h.trans (e.pow k).symm)⟩

theorem necessary {proper : Bool} {T : Finset Nat} (ok : Sufficient proper T)
    {r : Row} (g : Good r) : ∃ j ∈ T, 2 ≤ j ∧ ¬ Service proper r.1 r.2.1 j := by
  obtain ⟨hb,len,nd,pr,lo,miss⟩ := g
  by_contra! h
  obtain ⟨p,hp,k,hk,l,e,_⟩ := ok _ (by omega : 2 ≤ r.1) _ len nd
    (fun p hp => (pr p hp).1) h _ lo
  have a := (equivHit r.1 p r.2.2).mpr ⟨k,hk,l,e⟩
  have t : (data r).any (fun s => test s r.2.2) = true :=
    List.any_eq_true.mpr ⟨_,List.mem_map.mpr ⟨p,hp,rfl⟩,(test_iff _ _).mpr a⟩
  simp [t] at miss

theorem serves {proper : Bool} {r : Row} (g : Good r) {j : Nat}
    {s : Slot} (mem : s ∈ data r) (hit : Hit s j) : Service proper r.1 r.2.1 j := by
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp mem
  obtain ⟨k,hk,l,e⟩ := (equivHit _ _ _).mp hit
  obtain ⟨hb,_,_,pr,_⟩ := g
  refine ⟨p,hp,k,hk,l,e,fun _ => ⟨(pr p hp).1.one_lt,?_⟩⟩
  have a : r.1 ≤ r.1^k := by
    simpa using Nat.pow_le_pow_right (by omega : 0 < r.1) (show 1 ≤ k from hk)
  have c : r.1^(k+1) ≤ r.1^j := Nat.pow_le_pow_right (by omega) l
  rw [pow_succ] at c
  have := Nat.mul_le_mul_left (r.1^k) hb
  have := (pr p hp).2
  omega

def together (r t : Row) : Bool :=
  Periodic.check (data r ++ data t) ((r.2.1 ++ t.2.1).foldl max 0)

theorem count {proper : Bool} {T : Finset Nat} (rs : List Row)
    (need : ∀ r ∈ rs, ∃ j ∈ T, 2 ≤ j ∧ ¬ Service proper r.1 r.2.1 j) (good : ∀ r ∈ rs, Good r)
    (pairs : rs.Pairwise fun r t => together r t = true) :
    rs.length ≤ T.card := by
  induction rs generalizing T with
  | nil => simp
  | cons r rs ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp pairs
    have gr := good r (by simp)
    obtain ⟨j,hj,lo,fail⟩ := need r (by simp)
    have tail : ∀ t ∈ rs, Good t := fun t ht => good t (List.mem_cons_of_mem _ ht)
    have sz : rs.length ≤ (T.erase j).card := by
      refine ih ?_ tail rest
      intro t ht
      obtain ⟨i,hi,low,no⟩ := need t (List.mem_cons_of_mem _ ht)
      refine ⟨i,Finset.mem_erase.mpr ⟨?_,hi⟩,low,no⟩
      rintro rfl
      obtain ⟨s,hs,h⟩ := Periodic.check_sound (first t ht) _ lo
      rcases List.mem_append.mp hs with a|a
      · exact fail (serves gr a h)
      · exact no (serves (tail t ht) a h)
    rw [Finset.card_erase_of_mem hj] at sz
    have := Finset.card_pos.mpr ⟨j,hj⟩
    simp only [List.length_cons]
    omega

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
theorem examples : (∀ r ∈ rows, Good r) ∧ (rows.Pairwise fun r t => together r t = true) := by
  unfold Good
  decide +kernel

theorem eighteen_le {proper : Bool} {T : Finset Nat} (ok : Sufficient proper T) :
    18 ≤ T.card := count rows (fun _ h => necessary ok (examples.1 _ h)) examples.1 examples.2

#print axioms eighteen_le
end ModularCovers.TestBound
