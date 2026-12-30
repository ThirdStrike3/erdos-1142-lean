import SixJoint
import FourMasks
import SieveCore
import TripleCases

namespace ModularCovers.Sieve
open Periodic

def exponent : Nat → Nat
  | 181 => 351
  | 182 => 477
  | 183 => 697
  | 184 => 897
  | 185 => 924
  | 186 => 2856
  | 187 => 6732
  | 188 => 20475
  | j => j

def codes : List Nat :=
  (List.range' 3 186).filter fun i =>
    let j := exponent i
    j == 4 || (j%6 != 2 && j%6 != 4)

def possible (s : Slot) (j : Nat) : Bool :=
  if j ≤ 180 then test s j
  else if 599 < s.2 then true
  else if j ≤ 600 then test s j
  else TestBound.probe s j

theorem possible_of_hit {s : Slot} {j : Nat} (h : Hit s j) : possible s j := by
  unfold possible
  split
  · exact (test_iff _ _).mpr h
  split
  · rfl
  split
  · exact (test_iff _ _).mpr h
  · exact TestBound.probe_of_hit h

def mask (s : Slot) := Four.bits (codes.filter fun i => possible s (exponent i))

def rule (t : Table) : Rule :=
  (t.1.1,t.1.2,(t.2.map fun s => (s.2, mask s)).eraseDups)

def rules := tables.map rule

theorem option_mem {b p i j : Nat} {js : List Nat} (hp : p.Prime)
    (hi : i ∈ js) (hj : j ∈ js) (key : hasPair rules i j)
    (a : Four.Hit b p i) (c : Four.Hit b p j) :
    (p,mask (b%p,p)) ∈ options rules js := by
  obtain ⟨r,hr,e⟩ := List.any_eq_true.mp key
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hr
  simp only [rule,Bool.and_eq_true,beq_iff_eq] at e
  obtain ⟨rfl,rfl⟩ := e
  have root := joint ht hp a c
  unfold options
  rw [List.mem_eraseDups]
  refine List.mem_flatMap.mpr ⟨rule t,List.mem_filter.mpr ⟨List.mem_map.mpr ⟨t,ht,rfl⟩,?_⟩,?_⟩
  · exact Bool.and_eq_true_iff.mpr ⟨List.contains_iff_mem.mpr hi,List.contains_iff_mem.mpr hj⟩
  · exact List.mem_eraseDups.mpr (List.mem_map.mpr ⟨_,root,rfl⟩)

theorem covered {b p i : Nat} (hi : i ∈ codes) (h : Four.Hit b p (exponent i)) :
    (mask (b%p,p)).testBit i = true := by
  apply (Four.bits_spec _ _).mpr
  exact List.mem_filter.mpr ⟨hi,possible_of_hit (TestBound.at_iff.mpr h)⟩

end ModularCovers.Sieve
