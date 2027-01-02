import CutSound
import SixFamily

namespace ModularCovers.Six
open Cut
set_option maxHeartbeats 80000000
set_option maxRecDepth 24000
set_option Elab.async false

private def packRows (rs : List (List Nat)) :=
  rs.foldr (fun r v => Four.bits r + v * 2^1152) 0

open Lean Elab Tactic in
noncomputable def book : List Nat := by
  run_tac closeMainGoal `book (toExpr ((fullFamily.toChunks 32).map packRows))

theorem book_ok : Cut.correct book fullFamily := by
  unfold Cut.correct
  decide +kernel

abbrev Input := Seed × Nat

structure CutPage where
  states : List Seed
  proof : ∀ z ∈ states, Proved answers book z

structure Archive where
  pages : Pages
  ok : Valid answers book pages

def emptyArchive : Archive := ⟨[],by simp [Valid]⟩

def extend (a : Archive) (next : List CutPage) : Archive where
  pages := a.pages ++ [next.map CutPage.states]
  ok := by
    intro layer h
    rcases List.mem_append.mp h with m|m
    · exact a.ok _ m
    simp only [List.mem_singleton] at m
    subst layer
    intro xs hx
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hx
    exact p.proof

private noncomputable def run (a : Archive) (r : Input) :=
  Cut.check answers book a.pages 60 r.1.1 r.1.2.1 r.1.2.2 r.2

private theorem certify (a : Archive) (certs : List Input) (ss : List Seed)
    (h : ss = certs.map Prod.fst ∧ certs.all (run a) = true) :
    ∀ z ∈ ss, Proved answers book z := by
  intro z hz
  rw [h.1] at hz
  obtain ⟨⟨⟨k,y,n⟩,c⟩,m,rfl⟩ := List.mem_map.mp hz
  exact Cut.sound a.ok (List.all_eq_true.mp h.2 _ m)

private def parse (str : String) : List Input :=
  (str.splitOn "\n").filterMap fun s =>
    match (s.trimAscii.toString.splitOn " ").filterMap String.toNat? with
    | [_, k, y, n, c] => some ((k, y, n), c)
    | _ => none

open Lean Elab Tactic Command in
elab "cert_page " name:ident prev:ident raw:str : command => do
  let data := mkIdent (name.getId.appendAfter "Data")
  let keys := mkIdent (name.getId.appendAfter "Keys")
  elabCommand (← `(private noncomputable def $data : List Input := by
    run_tac closeMainGoal `data (toExpr (parse $raw))))
  elabCommand (← `(private noncomputable def $keys : List Seed := by
    run_tac closeMainGoal `keys (toExpr ((parse $raw).map Prod.fst))))
  elabCommand (← `(noncomputable def $name : CutPage :=
    ⟨$keys, certify $prev $data $keys (by decide +kernel)⟩))

end ModularCovers.Six
