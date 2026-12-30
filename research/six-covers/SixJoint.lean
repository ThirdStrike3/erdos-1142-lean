import LinearRoots

namespace ModularCovers.Sieve
open Periodic LinearRoots
abbrev Table := LinearRoots.Key

private def Checked (t : Table) : Prop := ∀ {b p : Nat}, p.Prime →
  Four.Hit b p t.1.1 → Four.Hit b p t.1.2 → (b%p,p) ∈ t.2

private structure Group where
  rows : List Table
  valid : ∀ t ∈ rows, Checked t

private theorem validateGroup (rows : List Table) (cs : List (Key × Data))
    (ok : rows = cs.map Prod.fst ∧ cs.all (fun t => validate t.1 t.2) = true) :
    ∀ t ∈ rows, Checked t := by
  intro t ht b p hp a e
  rw [ok.1] at ht
  obtain ⟨⟨key,data⟩,mt,rfl⟩ := List.mem_map.mp ht
  exact LinearRoots.sound (key := key) hp a e (List.all_eq_true.mp ok.2 _ mt)

private def raw := (include_str "six-joint.txt").splitOn "\n"
private def part (start size : Nat) :=
  LinearRoots.parse (String.intercalate "\n" ((raw.drop start).take size))

-- Split kernel reductions so that previous computations can be reclaimed.
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 30000000

open Lean Elab Tactic Command in
elab "root_block " name:ident start:num size:num : command => do
  let data := mkIdent (name.getId.appendAfter "Data")
  let keys := mkIdent (name.getId.appendAfter "Rows")
  elabCommand (← `(private noncomputable def $data : List (Key × Data) := by
    run_tac closeMainGoal `coefficients (toExpr (part $start $size))))
  elabCommand (← `(private def $keys : List Table := by
    run_tac closeMainGoal `roots (toExpr ((part $start $size).map Prod.fst))))
  elabCommand (← `(private def $name : Group :=
    ⟨$keys, validateGroup $keys $data (by decide +kernel)⟩))

-- First table index (zero-based) and number of consecutive tables.
root_block g0 0 17
root_block g17 17 9
root_block g26 26 9
root_block g35 35 3
root_block g38 38 10
root_block g48 48 4
root_block g52 52 5
root_block g57 57 7
root_block g64 64 2
root_block g66 66 2
root_block g68 68 1
root_block g69 69 3
root_block g72 72 5
root_block g77 77 2
root_block g79 79 2
root_block g81 81 1
root_block g82 82 1
root_block g83 83 1
root_block g84 84 1
root_block g85 85 5
root_block g90 90 2
root_block g92 92 1
root_block g93 93 1
root_block g94 94 2
root_block g96 96 2
root_block g98 98 2
root_block g100 100 2
root_block g102 102 2
root_block g104 104 1
root_block g105 105 1
root_block g106 106 1
root_block g107 107 1
root_block g108 108 1
root_block g109 109 1
root_block g110 110 1
root_block g111 111 1
root_block g112 112 1
root_block g113 113 1
root_block g114 114 1

private def groups :=
  [g0, g17, g26, g35, g38, g48, g52, g57,
   g64, g66, g68, g69, g72, g77, g79, g81,
   g82, g83, g84, g85, g90, g92, g93, g94,
   g96, g98, g100, g102, g104, g105, g106, g107,
   g108, g109, g110, g111, g112, g113, g114]

def tables := groups.flatMap Group.rows

theorem joint {b p : Nat} {t : Table} (mem : t ∈ tables) (hp : p.Prime)
    (a : Four.Hit b p t.1.1) (c : Four.Hit b p t.1.2) : (b%p,p) ∈ t.2 := by
  obtain ⟨g,_,ht⟩ := List.mem_flatMap.mp mem
  exact g.valid t ht hp a c

#print axioms joint
end ModularCovers.Sieve
