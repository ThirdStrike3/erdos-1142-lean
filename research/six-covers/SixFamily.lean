import SixProjected
import SixExtra
import TransversalSearch

namespace ModularCovers.Six
open Transversal

def fullFamily := projected ++ specialEdges

private def parsed : List (List Nat) :=
  (((include_str "sets.txt").splitOn "\n").map fun s =>
    (s.trimAscii.toString.splitOn " ").filterMap String.toNat?).filter (!·.isEmpty)

open Lean Elab Tactic in
def answers : List (List Nat) := by
  run_tac closeMainGoal `answers (toExpr parsed)

end ModularCovers.Six
