import Segment
import Mathlib.Data.Nat.ModEq

namespace Sieve

/-- The inverse lets the kernel reconstruct all forbidden residues. -/
structure ProgressionRow where
  p : Nat
  mask : Nat
  inv : Nat

def wideCheck (m K : Nat) (row : ProgressionRow) : Bool :=
  maskOK m row.p K row.mask row.inv

theorem widePass {m i K : Nat} {row : ProgressionRow}
    (h : Clear (m*i)) (ht : 2^K + row.p < m*i) (hc : wideCheck m K row) :
    row.mask.testBit (i % row.p) := by
  exact maskPass h ht hc

theorem wideForce {n K : Nat} {row : ProgressionRow}
    (h : Clear n) (ht : 2^K + row.p < n) (hc : wideCheck 1 K row)
    (mask : row.mask = 1) : row.p ∣ n := by
  have e := widePass (m:=1) (i:=n) (by simpa using h) (by simpa using ht) hc
  rw [mask, show (1:Nat) = 2^0 by rfl, Nat.testBit_two_pow, decide_eq_true_eq] at e
  exact Nat.dvd_of_mod_eq_zero e.symm

/-- A split stores the surviving residues and the inverse of the current stride. -/
structure Split where
  p : Nat
  residues : List Nat
  inv : Nat

def splitOK (stride : Nat) (s : Split) : Bool :=
  decide (1 < s.p ∧ (stride * s.inv) % s.p = 1)

def digit (start : Nat) (s : Split) (r : Nat) : Nat :=
  ((r + s.p - start % s.p) * s.inv) % s.p

private theorem digit_eq {start stride t : Nat} {s : Split}
    (ok : splitOK stride s) :
    digit start s ((start + stride*t) % s.p) = t % s.p := by
  have ⟨hp, hi⟩ := of_decide_eq_true ok
  have hs : start % s.p < s.p := Nat.mod_lt _ (by omega)
  have sub : (start + stride*t) % s.p + s.p - start % s.p + start % s.p =
      (start + stride*t) % s.p + s.p := by omega
  have eq : (start + stride*t) % s.p + s.p - start % s.p ≡ stride*t [MOD s.p] := by
    apply Nat.ModEq.add_right_cancel (c := start % s.p) (d := start) (Nat.mod_modEq ..)
    rw [sub, Nat.add_comm (stride*t) start, Nat.add_modulus_modEq_iff]
    exact Nat.mod_modEq ..
  have inv : stride * s.inv ≡ 1 [MOD s.p] := by
    simpa [Nat.ModEq, Nat.mod_eq_of_lt hp] using hi
  have result := eq.mul_right s.inv
  rw [show stride*t*s.inv = stride*s.inv*t by ac_rfl] at result
  exact result.trans (by simpa using inv.mul_right t)

def splitChecks (filters : List ProgressionRow) : Nat → List Split → Bool
  | _, [] => true
  | stride, s :: next =>
    splitOK stride s &&
    filters.any (fun row => decide (row.p = s.p) &&
      (List.range s.p).all (fun r => !row.mask.testBit r || s.residues.contains r)) &&
    splitChecks filters (stride*s.p) next

/-- Apply a terminal checker after refining the initial progression by CRT. -/
def cover (leaf : Nat → Nat → Bool) (stop : Nat) :
    List Split → Nat → Nat → Bool
  | splits, start, stride =>
    if stop ≤ start then true
    else match splits with
      | [] => leaf start stride
      | s :: next => s.residues.all fun r =>
        cover leaf stop next (start + stride * digit start s r) (stride * s.p)

/-- Combine individually checked branches without evaluating a single large CRT tree. -/
theorem cover_children {leaf : Nat → Nat → Bool} {stop start stride : Nat}
    {s : Split} {next : List Split}
    (children : s.residues.all (fun r =>
      cover leaf stop next (start + stride * digit start s r) (stride * s.p))) :
    cover leaf stop (s :: next) start stride := by
  by_cases h : stop ≤ start <;> simp [cover, h, children]

def finalStride : Nat → List Split → Nat
  | stride, [] => stride
  | stride, s :: next => finalStride (stride * s.p) next

theorem cover_sound_of (P : Nat → Prop) {filters : List ProgressionRow} {stop first : Nat}
    {leaf : Nat → Nat → Bool} (splits : List Split) {start stride t : Nat}
    (terminal : ∀ a j, first ≤ a → a + finalStride stride splits * j < stop →
      P (a + finalStride stride splits * j) → leaf a (finalStride stride splits) →
      (∀ row ∈ filters, row.mask.testBit ((a + finalStride stride splits * j) % row.p)) →
      False)
    (lower : first ≤ start) (checks : splitChecks filters stride splits)
    (empty : cover leaf stop splits start stride)
    (lt : start + stride*t < stop)
    (property : P (start + stride*t))
    (passes : ∀ row ∈ filters, row.mask.testBit ((start + stride*t) % row.p)) : False := by
  induction splits generalizing start stride t with
  | nil =>
    exact terminal start t lower lt property (by simpa [cover, show ¬ stop ≤ start by omega] using empty)
      passes
  | cons s next ih =>
    simp only [splitChecks, Bool.and_eq_true, List.any_eq_true,
      decide_eq_true_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true,
      Bool.not_eq_true', List.contains_iff_mem] at checks
    obtain ⟨⟨ok, row, mem, eq, allowed⟩, checks⟩ := checks
    let r := (start + stride*t) % s.p
    have hp := (of_decide_eq_true ok).1
    have member : r ∈ s.residues := by
      apply (allowed r (Nat.mod_lt _ (by omega))).resolve_left
      simp [r, ← eq, passes row mem]
    have child := List.all_eq_true.mp (by simpa [cover, show ¬ stop ≤ start by omega] using empty)
      r member
    have digitValue : digit start s r = t % s.p := digit_eq ok
    have rewriteIndex : start + stride * digit start s r + stride * s.p * (t / s.p) =
        start + stride*t := by
      rw [digitValue, Nat.mul_assoc, Nat.add_assoc, ← Nat.mul_add, Nat.mod_add_div]
    exact ih terminal (by omega) checks child (by rwa [rewriteIndex]) (by rwa [rewriteIndex]) (by rwa [rewriteIndex])

theorem cover_sound {filters : List ProgressionRow} {stop first : Nat}
    {leaf : Nat → Nat → Bool} (splits : List Split) {start stride t : Nat}
    (terminal : ∀ a j, first ≤ a → a + finalStride stride splits * j < stop →
      leaf a (finalStride stride splits) →
      (∀ row ∈ filters, row.mask.testBit ((a + finalStride stride splits * j) % row.p)) →
      False)
    (lower : first ≤ start) (checks : splitChecks filters stride splits)
    (empty : cover leaf stop splits start stride)
    (lt : start + stride*t < stop)
    (passes : ∀ row ∈ filters, row.mask.testBit ((start + stride*t) % row.p)) : False := by
  exact cover_sound_of (fun _ => True) splits (fun a j ha lt _ => terminal a j ha lt)
    lower checks empty lt trivial passes

/-- The terminal mask is indexed by progression steps. The stored inverse
translates the initial absolute multiplier to the corresponding mask phase. -/
structure StridedRow where
  source : ProgressionRow
  inv : Nat
  mask : Nat
  depth : Nat

def stridedOK (stride width : Nat) (rows : List ProgressionRow) (r : StridedRow) : Bool :=
  let p := r.source.p
  decide (1 < p ∧ (stride * r.inv) % p = 1 ∧ width + p ≤ p * 2^r.depth) &&
  rows.any (fun row => decide (row.p = p ∧ row.mask = r.source.mask)) &&
  (List.range p).all fun j => !r.source.mask.testBit ((stride*j) % p) || r.mask.testBit j

def stridedBlock (start stride stop : Nat) (rows : List StridedRow) : Nat :=
  rows.foldr (fun r acc =>
    (tile r.source.p r.mask r.depth >>> ((start*r.inv) % r.source.p)) &&& acc)
    (2^((stop - 1 - start)/stride + 1) - 1)

private theorem strided_survives {rows : List ProgressionRow} {tileRows : List StridedRow}
    {start stride stop j width : Nat} (valid : tileRows.all (stridedOK stride width rows))
    (hs : 0 < stride) (lt : start + stride*j < stop) (hj : j < width)
    (kept : ∀ row ∈ rows, row.mask.testBit ((start + stride*j) % row.p)) :
    (stridedBlock start stride stop tileRows).testBit j := by
  induction tileRows with
  | nil =>
    have bound := (Nat.le_div_iff_mul_le hs).2 (show j*stride ≤ stop-1-start by
      rw [Nat.mul_comm]; omega)
    simp [stridedBlock, show j < (stop-1-start)/stride+1 by omega]
  | cons r rs ih =>
    rw [List.all_cons, Bool.and_eq_true] at valid
    obtain ⟨ok, rest⟩ := valid
    simp only [stridedOK, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
      List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true'] at ok
    obtain ⟨⟨⟨hp, inv, span⟩, source, mem, ep, ez⟩, perm⟩ := ok
    change ((tile r.source.p r.mask r.depth >>> ((start*r.inv) % r.source.p)) &&&
      stridedBlock start stride stop rs).testBit j = true
    rw [Nat.testBit_and, Bool.and_eq_true, Nat.testBit_shiftRight]
    refine ⟨bit_tile ?_ ?_, ih rest⟩
    · have := Nat.mod_lt (start*r.inv) (show 0 < r.source.p by omega)
      omega
    let x := ((start*r.inv) % r.source.p + j) % r.source.p
    apply (perm x (Nat.mod_lt _ (by omega))).resolve_left
    have hi : stride * r.inv ≡ 1 [MOD r.source.p] := by
      simpa [Nat.ModEq, Nat.mod_eq_of_lt hp] using inv
    have phase : stride*x ≡ start+stride*j [MOD r.source.p] := by
      apply ((Nat.mod_modEq _ _).mul_left _).trans
      apply ((Nat.mod_modEq _ _).add_right j |>.mul_left stride).trans
      rw [Nat.mul_add, show stride * (start * r.inv) = (stride*r.inv)*start by ac_rfl]
      simpa using (hi.mul_right start).add_right (stride*j)
    rw [show (stride*x) % r.source.p = (start+stride*j) % r.source.p from phase, ← ep, ← ez]
    simp [kept source mem]

def validProgression (m K first : Nat) (row : ProgressionRow) : Bool :=
  decide (2^K + row.p < m * first) && wideCheck m K row

theorem progression {m K first width : Nat} {rows : List ProgressionRow}
    {splits : List Split} {tileRows : List StridedRow}
    (valid : rows.all (validProgression m K first)) (checks : splitChecks rows 1 splits)
    (tiles : tileRows.all (stridedOK (finalStride 1 splits) width rows))
    {start stop : Nat} (lo : first ≤ start)
    (hs : 0 < finalStride 1 splits) (span : stop ≤ start + finalStride 1 splits * width)
    (empty : cover (fun a d => stridedBlock a d stop tileRows == 0) stop splits start 1) :
    Covered m start stop := by
  intro i hstart hstop clear
  have eq : start + 1*(i-start) = i := by omega
  apply cover_sound (first:=start) splits ?_ (Nat.le_refl _) checks empty (by rwa [eq])
  · intro row mem
    rw [eq]
    have hv := List.all_eq_true.mp valid row mem
    simp only [validProgression, Bool.and_eq_true, decide_eq_true_eq] at hv
    exact widePass clear (Nat.lt_of_lt_of_le hv.1
      (Nat.mul_le_mul_left m (Nat.le_trans lo hstart))) hv.2
  · intro a j lower lt zero kept
    have hj : j < width := by
      by_contra! hn
      have := Nat.mul_le_mul_left (finalStride 1 splits) hn
      omega
    have bit := strided_survives tiles hs lt hj kept
    rw [beq_iff_eq.mp zero] at bit
    simp at bit

#print axioms wideForce
#print axioms progression
end Sieve
