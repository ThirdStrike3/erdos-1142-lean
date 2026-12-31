import PlanMisses
namespace ModularCovers.Sieve.Plan
set_option maxRecDepth 24000
set_option maxHeartbeats 30000000
set_option Elab.async false

private def branches : List Nat → List Branch
  | i :: w :: xs => (i,w) :: branches xs
  | _ => []

private def lines := (include_str "plans.txt").splitOn "\n"
private def parse (s : String) : Option Node :=
  match (s.trimAscii.toString.splitOn " ").filterMap String.toNat? with
  | n::m::u::w::xs => some ((m,u,w),xs.take (n+1),branches (xs.drop (n+1)))
  | _ => none

structure Block (n : Nat) where
  states : List State
  proof : ∀ z ∈ states, Safe n z

private def layer {n} (bs : List (Block n)) := bs.map Block.states

private theorem layerOk {n} (bs : List (Block n)) : Valid n (layer bs) := by
  intro xs hx
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp hx
  exact b.proof

private theorem certify {n} (bs : List (Block n)) (ns : List Node)
    (zs : List State)
    (ok : zs = ns.map Prod.fst ∧ ∀ node ∈ ns, checkNode misses (layer bs) n node) :
    ∀ z ∈ zs, Safe (n+1) z := by
  rw [ok.1]
  intro z hz
  obtain ⟨node,h,rfl⟩ := List.mem_map.mp hz
  exact sound misses_ok (layerOk bs) (ok.2 _ h)

open Lean Elab Tactic Command in
elab "plan_block " name:ident prev:ident depth:num start:num count:num : command => do
  let data := mkIdent (name.getId.appendAfter "Data")
  let keys := mkIdent (name.getId.appendAfter "Keys")
  elabCommand (← `(private noncomputable def $data : List Node := by
    run_tac closeMainGoal `data (toExpr (((lines.drop $start).take $count).filterMap parse))))
  elabCommand (← `(private noncomputable def $keys : List State := by
    run_tac closeMainGoal `keys (toExpr ((((lines.drop $start).take $count).filterMap parse).map Prod.fst))))
  elabCommand (← `(private noncomputable def $name : Block $depth :=
    ⟨$keys, certify $prev $data $keys (by unfold checkNode; decide +kernel)⟩))

private def l0 : List (Block 0) := []
plan_block g0 l0 1 0 32
plan_block g32 l0 1 32 32
plan_block g64 l0 1 64 32
plan_block g96 l0 1 96 32
plan_block g128 l0 1 128 32
plan_block g160 l0 1 160 32
plan_block g192 l0 1 192 32
plan_block g224 l0 1 224 32
plan_block g256 l0 1 256 32
plan_block g288 l0 1 288 32
plan_block g320 l0 1 320 32
plan_block g352 l0 1 352 32
plan_block g384 l0 1 384 32
plan_block g416 l0 1 416 32
plan_block g448 l0 1 448 32
plan_block g480 l0 1 480 32
plan_block g512 l0 1 512 32
plan_block g544 l0 1 544 32
plan_block g576 l0 1 576 32
plan_block g608 l0 1 608 32
plan_block g640 l0 1 640 32
plan_block g672 l0 1 672 32
plan_block g704 l0 1 704 32
plan_block g736 l0 1 736 32
plan_block g768 l0 1 768 32
plan_block g800 l0 1 800 32
plan_block g832 l0 1 832 32
plan_block g864 l0 1 864 32
plan_block g896 l0 1 896 30

noncomputable def l1 : List (Block 1) := [g0, g32, g64, g96, g128, g160, g192, g224, g256, g288, g320, g352, g384, g416, g448, g480, g512, g544, g576, g608, g640, g672, g704, g736, g768, g800, g832, g864, g896]

end ModularCovers.Sieve.Plan
