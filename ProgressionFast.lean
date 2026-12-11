import Progression

namespace Sieve

def phasedMask (start : Nat) (r : StridedRow) : Nat :=
  tile r.source.p r.mask r.depth >>> ((start*r.inv) % r.source.p)

/-- Apply filters in order and stop as soon as the live mask vanishes. -/
def shortMask (start : Nat) : List StridedRow → Nat → Nat
  | [], acc => acc
  | r :: rest, acc =>
    if acc = 0 then 0 else shortMask start rest (phasedMask start r &&& acc)

private theorem fold_and (start : Nat) (rows : List StridedRow) (x acc : Nat) :
    rows.foldr (fun r a => phasedMask start r &&& a) (x &&& acc) =
      x &&& rows.foldr (fun r a => phasedMask start r &&& a) acc := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.foldr_cons, ih]
    ac_rfl

theorem shortMask_eq (start : Nat) (rows : List StridedRow) (acc : Nat) :
    shortMask start rows acc = rows.foldr (fun r a => phasedMask start r &&& a) acc := by
  induction rows generalizing acc with
  | nil => rfl
  | cons r rs ih =>
    by_cases zero : acc = 0
    · subst acc
      have z := fold_and start (r :: rs) 0 0
      simpa [shortMask] using z.symm
    · simp [shortMask, zero, ih, fold_and]

def shortBlock (start stride stop : Nat) (rows : List StridedRow) : Nat :=
  shortMask start rows (2^((stop - 1 - start)/stride + 1) - 1)

theorem shortBlock_eq (start stride stop : Nat) (rows : List StridedRow) :
    shortBlock start stride stop rows = stridedBlock start stride stop rows :=
  shortMask_eq ..

theorem cover_congr {left right : Nat → Nat → Bool}
    (eq : ∀ a d, left a d = right a d) (stop : Nat) (splits : List Split)
    (start stride : Nat) : cover left stop splits start stride =
      cover right stop splits start stride := by
  induction splits generalizing start stride with
  | nil => simp [cover, eq]
  | cons s next ih =>
    simp only [cover, ih]

theorem progressionShort {m K first width : Nat} {rows : List ProgressionRow}
    {splits : List Split} {tileRows : List StridedRow}
    (valid : rows.all (validProgression m K first)) (checks : splitChecks rows 1 splits)
    (tiles : tileRows.all (stridedOK (finalStride 1 splits) width rows))
    {start stop : Nat} (lo : first ≤ start)
    (hs : 0 < finalStride 1 splits) (span : stop ≤ start + finalStride 1 splits * width)
    (empty : cover (fun a d => shortBlock a d stop tileRows == 0) stop splits start 1) :
    Covered m start stop := by
  apply progression valid checks tiles lo hs span
  exact cover_congr (fun a d => congrArg (· == 0) (shortBlock_eq a d stop tileRows))
    stop splits start 1 ▸ empty

#print axioms shortBlock_eq
#print axioms progressionShort

end Sieve
