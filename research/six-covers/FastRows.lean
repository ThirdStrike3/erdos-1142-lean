import PeriodicSlots
import FourMasks

namespace ModularCovers.Six.Fast
open Periodic

-- The witness digit at j stores the slot number in its low three bits
-- and the earlier exponent k in the remaining bits.
def early (ss : List Slot) (code j : Nat) : Bool :=
  let digit := (code >>> (12*j)) % 4096
  let k := digit / 8
  match ss[digit%8]? with
  | none => false
  | some s => decide (0 < k ∧ k < j) && (s.1^j+1)%s.2 == s.1^k%s.2

theorem early_sound {ss : List Slot} {code j : Nat} (h : early ss code j) :
    ∃ s ∈ ss, Hit s j := by
  unfold early at h
  dsimp only at h
  split at h
  · contradiction
  · rename_i s e
    simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
    exact ⟨s,List.mem_of_getElem? e,_,h.1.1,h.1.2,h.2⟩

def fastBad (s : Slot) : Pattern :=
  let d := period s
  let m := Four.bits ((List.range' 1 d).map fun k => s.1^k%s.2)
  (d,(List.range d).filter fun r => !m.testBit ((s.1^r+1)%s.2))

theorem fastBad_eq (s : Slot) : fastBad s = bad s := by
  unfold fastBad bad
  dsimp only
  congr 2
  funext r
  apply congrArg Bool.not
  exact Bool.eq_iff_iff.mpr ((Four.bits_spec ..).trans List.contains_iff_mem.symm)

def limit (ss : List Slot) := (ss.map period).foldl max 0

def check (ss : List Slot) (code : Nat) : Bool :=
  let n := limit ss
  (ss.all fun s => valid s n) &&
  ((List.range' 2 (n-1)).all (early ss code)) &&
  excluded [] ((ss.map fastBad).insertionSort (fun a b => a.2.length ≤ b.2.length))

theorem sound {ss : List Slot} {code : Nat} (h : check ss code) (j : Nat) (lo : 2 ≤ j) :
    ∃ s ∈ ss, Hit s j := by
  have eq : fastBad = bad := funext fastBad_eq
  simp only [check,eq,Bool.and_eq_true,List.all_eq_true] at h
  by_cases e : j ≤ limit ss
  · exact early_sound (h.1.2 j (List.mem_range'.mpr ⟨j-2,by omega,by omega⟩))
  by_contra hn
  apply exclude_sound j _ _ h.2 (by simp)
  intro t ht
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ((List.mem_insertionSort _).mp ht)
  exact miss (h.1.1 s hs) (by omega) fun hit => hn ⟨s,hs,hit⟩

-- Untrusted witness generation, used only at elaboration time.
def encode (ss : List Slot) : Nat := Id.run do
  let mut out := 0
  for j in List.range' 2 (limit ss - 1) do
    for (s,i) in ss.zipIdx do
      let y := (s.1^j+1)%s.2
      if let some k := (List.range' 1 (j-1)).find? (fun k => y == s.1^k%s.2) then
        out := out ||| ((8*k+i) <<< (12*j))
        break
  return out

end ModularCovers.Six.Fast
