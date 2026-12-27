import FourMasks

namespace ModularCovers.Five
open Four
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def wanted : List Nat := [3,5,7,11,13,17,19,23,41,59]
def early : List Nat := [3,4,5,6,7,9,11,12,13,15,17,18]
def tests : List Nat := early ++ [19,21,23,24,25,33,126]

private def lines := (include_str "five-tables.txt").splitOn "\n"
private def nums (s : String) := (s.splitOn " ").map fun x => x.toNat?.getD 0
def primes := nums (lines[0]?.getD "")
def patterns := nums (lines[1]?.getD "")

private def pairs : List (Nat × Nat) :=
  tests.map (fun h => (2,h)) ++
  early.flatMap fun j => (early.filter (j < ·)).map fun h => (j,h)

private def parse (s : String) : List Int :=
  (s.splitOn " ").map fun x => x.toInt?.getD 0

private def table (j h : Nat) : List (List Cert) :=
  let s := lines[2 + pairs.idxOf (j,h)]?.getD ""
  let cs := (s.splitOn ";").map fun v =>
    let t := v.splitOn ":"
    (parse (t[0]?.getD ""), parse (t[1]?.getD ""))
  (List.range (j-1)).map fun i => (cs.drop (i*(h-1))).take (h-1)

private def validPair (j h : Nat) : Bool :=
  tableOK primes j h (table j h)

theorem earlyJoint : early.Pairwise (Joint primes) := by
  have hp : ∀ p ∈ primes, Nat.Prime p := by native_decide
  have hc : early.Pairwise (fun j h => validPair j h = true) := by native_decide
  exact hc.imp fun {j h} ok => fun {_ _} hp' a b => joint_of_table (table j h) hp ok hp' a b

theorem reserved : ∀ h ∈ tests, Joint [2,3,7] 2 h := by
  have ok : ∀ h ∈ tests, tableOK [2,3,7] 2 h (table 2 h) = true := by native_decide
  intro h hh
  exact joint_of_table (table 2 h) (by decide) (ok h hh)

#print axioms earlyJoint
#print axioms reserved
end ModularCovers.Five
