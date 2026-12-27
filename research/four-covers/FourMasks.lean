import FourBezout

namespace ModularCovers.Four

/-- Bit j is set when j occurs in the supplied list. -/
def bits : List Nat → Nat
  | [] => 0
  | j::js => 2^j ||| bits js

theorem bits_spec (js : List Nat) (j : Nat) :
    (bits js).testBit j = true ↔ j ∈ js := by
  induction js with
  | nil => simp [bits]
  | cons a js ih => simp only [bits, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq, ih, List.mem_cons]; rw [eq_comm (a := a)]

def tag (p : Nat) : Nat :=
  if p ∈ [11,13,23,41] then p else 0

abbrev Row := Nat × Nat

def seen (p a j : Nat) : Bool :=
  let r := (a^j+1)%p
  (List.range' 1 (j-1)).any fun k => r == a^k%p

theorem seen_of_hit {p b j} (h : Hit b p j) : seen p (b%p) j := by
  obtain ⟨k,hk,hj,he⟩ := h
  have hm : b%p ≡ b [MOD p] := Nat.mod_modEq ..
  refine List.any_eq_true.mpr ⟨k, ?_, beq_iff_eq.mpr ?_⟩
  · exact List.mem_range'.mpr ⟨k-1, by omega, by omega⟩
  · exact ((hm.pow j).add_right 1).trans (he.trans (hm.pow k).symm)

def test (menu : List Row) (js : List Nat) (p a : Nat) : Bool :=
  let m := bits (js.filter (seen p a))
  menu.any fun r => (r.1 == 0 || r.1 == p) && (m ||| r.2 == r.2)

def represents (b p : Nat) (js : List Nat) (r : Row) : Prop :=
  (r.1 = 0 ∨ r.1 = p) ∧ ∀ j ∈ js, Hit b p j → r.2.testBit j

theorem represents_of_test {menu js p b} (h : test menu js p (b%p)) :
    ∃ r ∈ menu, represents b p js r := by
  simp only [test, List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨r,hr,hp,he⟩ := h
  refine ⟨r,hr,hp,fun j hj hit => ?_⟩
  have hbit := (bits_spec _ j).mpr (List.mem_filter.mpr ⟨hj, seen_of_hit hit⟩)
  have eq := congrArg (fun m : Nat => m.testBit j) he
  simpa [Nat.testBit_or, hbit] using eq.symm

def clash (x y : Row) : Bool := x.1 != 0 && x.1 == y.1

def misses (m : Nat) (x y z : Row) : Bool :=
  (m &&& (x.2 ||| y.2 ||| z.2)) != m || clash x y || clash y z || clash x z ||
  ([x.1,y.1,z.1].contains 13 && [x.1,y.1,z.1].contains 41)

end ModularCovers.Four
