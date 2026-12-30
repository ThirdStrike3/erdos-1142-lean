import EighteenLower

namespace ModularCovers.TestBound.Endpoints
open Periodic
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

/-- Only tests in this class can detect the auxiliary examples. -/
def free (j : Nat) : Bool :=
  j % 6 == 3 && ![3,9,15,21,33,99].contains j

def fixed := rows.take 16

def safe (r : Row) : Bool :=
  let ss := data r
  let n := r.2.1.foldl max 0
  ss.all (fun s => valid s n) &&
    (List.range' 2 (n-1)).all (fun j => !free j || ss.any fun s => test s j) &&
    excluded [(3,6)] (ss.map bad)

theorem safe_rows : ∀ r ∈ fixed, safe r = true := by decide +kernel

theorem reserve {proper : Bool} {T : Finset Nat} (ok : Sufficient proper T) :
    16 + (T.filter fun j => free j = true).card ≤ T.card := by
  have good : ∀ r ∈ fixed, Good r := fun r h => examples.1 r (List.mem_of_mem_take h)
  have need : ∀ r ∈ fixed, ∃ j ∈ T.filter (fun j => ¬free j = true),
      2 ≤ j ∧ ¬ Service proper r.1 r.2.1 j := by
    intro r hr
    obtain ⟨j,hj,lo,no⟩ := necessary ok (good r hr)
    refine ⟨j,Finset.mem_filter.mpr ⟨hj,?_⟩,lo,no⟩
    intro hf
    have z := safe_rows r hr
    simp only [safe,Bool.and_eq_true,List.all_eq_true] at z
    by_cases e : j ≤ r.2.1.foldl max 0
    · have a := z.1.2 j (List.mem_range'.mpr ⟨j-2,by omega,by omega⟩)
      simp only [hf,Bool.not_true,Bool.false_or,List.any_eq_true,test_iff] at a
      obtain ⟨s,hs,x⟩ := a
      exact no (serves (good _ hr) hs x)
    · have eq : j%6 = 3 := eq_of_beq (Bool.and_eq_true_iff.mp hf).1
      apply exclude_sound j _ _ z.2 (by simp [eq])
      intro t ht
      obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ht
      exact miss (z.1.1 _ hs) (by omega) fun x => no (serves (good _ hr) hs x)
  have a := count fixed need good (show fixed.Pairwise _ from examples.2.take)
  have b := Finset.card_filter_add_card_filter_not (s := T) (fun j => free j = true)
  rw [show fixed.length = 16 by decide] at a
  omega

/-- Exceptions before the periodic regime, then necessary residues for each slot. -/
structure Spec where
  row : Row
  bound : Nat
  early : List Nat
  tail : List Pattern

def fits (ps : List Pattern) (j : Nat) : Bool :=
  ps.all fun t => t.2.contains (j%t.1)

def possible (c : Spec) (j : Nat) : Bool :=
  c.early.contains j || fits c.tail j

/-- A proposed period is checked directly, even for the large prime 19381. -/
def matchesSlot (s : Slot) (t : Pattern) (n : Nat) : Bool :=
  let d := t.1
  let xs := (List.range' 1 d).map fun k => s.1^k%s.2
  decide (0 < d ∧ d ≤ n ∧ s.1^d%s.2 = 1%s.2) &&
    (List.range d).all fun r => t.2.contains r || xs.contains ((s.1^r+1)%s.2)

theorem matches_sound {s : Slot} {t : Pattern} {j n : Nat}
    (v : matchesSlot s t n) (gt : n < j) (no : ¬Hit s j) : j%t.1 ∈ t.2 := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp v
  obtain ⟨pos,le,e⟩ := of_decide_eq_true a
  have cyc : s.1^t.1 ≡ 1 [MOD s.2] := e
  have h := (cyc.pow (j/t.1)).mul_left (s.1^(j%t.1))
  rw [one_pow,mul_one,← pow_mul,← pow_add,Nat.mod_add_div] at h
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp b _ (List.mem_range.mpr
    (Nat.mod_lt j pos))) with m|m
  · exact List.contains_iff_mem.mp m
  obtain ⟨k,hk,eq⟩ := List.mem_map.mp (List.contains_iff_mem.mp m)
  obtain ⟨i,hi,ei⟩ := List.mem_range'.mp hk
  exact (no ⟨k,by omega,by omega,(h.add_right 1).trans eq.symm⟩).elim

def verified (c : Spec) : Prop :=
  Good c.row ∧
  c.tail.all (fun t => (data c.row).any fun s => matchesSlot s t c.bound) = true ∧
  (List.range' 2 (c.bound-1)).all (fun j =>
    (data c.row).any (fun s => test s j) || (free j && possible c j)) = true ∧
  99 ≤ c.bound ∧ (6,[3]) ∈ c.tail

theorem require {proper : Bool} {T : Finset Nat} (ok : Sufficient proper T)
    (c : Spec) (v : verified c) :
    ∃ j ∈ T.filter (fun j => free j = true), possible c j = true := by
  obtain ⟨g,valids,pre,le,mem⟩ := v
  obtain ⟨j,hj,lo,no⟩ := necessary ok g
  suffices h : free j = true ∧ possible c j = true from
    ⟨j,Finset.mem_filter.mpr ⟨hj,h.1⟩,h.2⟩
  by_cases e : j ≤ c.bound
  · have z := List.all_eq_true.mp pre j (List.mem_range'.mpr ⟨j-2,by omega,by omega⟩)
    rcases Bool.or_eq_true_iff.mp z with a|a
    · obtain ⟨s,hs,x⟩ := List.any_eq_true.mp a
      exact (no (serves g hs ((test_iff _ _).mp x))).elim
    exact Bool.and_eq_true_iff.mp a
  have all : ∀ t ∈ c.tail, j%t.1 ∈ t.2 := by
    intro t ht
    obtain ⟨s,hs,a⟩ := List.any_eq_true.mp (List.all_eq_true.mp valids _ ht)
    exact matches_sound a (by omega) fun x => no (serves g hs x)
  have mod : j%6 = 3 := by simpa using all _ mem
  refine ⟨?_,Bool.or_eq_true_iff.mpr (.inr (List.all_eq_true.mpr fun t h =>
    List.contains_iff_mem.mpr (all _ h)))⟩
  simp [free,mod]
  omega
#print axioms reserve
end ModularCovers.TestBound.Endpoints
