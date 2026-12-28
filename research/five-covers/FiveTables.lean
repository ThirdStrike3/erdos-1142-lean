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
open Lean Elab Tactic in
def primes : List Nat := by
  run_tac closeMainGoal `primes (toExpr (nums (lines[0]?.getD "")))
open Lean Elab Tactic in
def patterns : List Nat := by
  run_tac closeMainGoal `patterns (toExpr (nums (lines[1]?.getD "")))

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

private def fac : Nat → Nat
  | 0 => 1
  | n+1 => (n+1) * fac n

private theorem dvdFac {m : Nat} (hm : 2 ≤ m) (n : Nat) (h : m ≤ n) : m ∣ fac n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [fac]
    rcases Nat.eq_or_lt_of_le h with e|lt
    · exact dvd_mul_of_dvd_left (dvd_of_eq e) _
    · exact dvd_mul_of_dvd_right (ih (by omega)) _

private def cutoff (p : Nat) : Nat :=
  if p ≤ 25 then 5 else if p ≤ 625 then 25 else 500

private def primeTest (p : Nat) : Bool :=
  p == 2 || p == 3 || p == 5 ||
    (decide (2 ≤ p) && decide (p < (cutoff p + 1) * (cutoff p + 1)) &&
      (p.gcd (fac (cutoff p)) == 1))

private theorem primeTest_sound (p : Nat) (h : primeTest p = true) : Nat.Prime p := by
  simp only [primeTest, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with ((rfl|rfl)|rfl)|⟨⟨lo,hi⟩,cop⟩
  · decide
  · decide
  · decide
  refine Nat.prime_def_le_sqrt.mpr ⟨lo, ?_⟩
  intro m hm le dv
  have bound := Nat.sqrt_lt.mpr hi
  have d := Nat.dvd_gcd dv (dvdFac hm (cutoff p) (by omega))
  rw [cop, Nat.dvd_one] at d
  omega

theorem primes_checked : ∀ p ∈ primes, Nat.Prime p := by
  have ok : primes.all primeTest = true := by decide +kernel
  exact fun p hp => primeTest_sound p (List.all_eq_true.mp ok p hp)

#print axioms primes_checked

theorem earlyJoint : early.Pairwise (Joint primes) := by
  have hp := primes_checked
  have hc : early.Pairwise (fun j h => validPair j h = true) := by native_decide
  exact hc.imp fun {j h} ok => fun {_ _} hp' a b => joint_of_table (table j h) hp ok hp' a b

theorem reserved : ∀ h ∈ tests, Joint [2,3,7] 2 h := by
  have ok : ∀ h ∈ tests, tableOK [2,3,7] 2 h (table 2 h) = true := by native_decide
  intro h hh
  exact joint_of_table (table 2 h) (by decide) (ok h hh)

#print axioms earlyJoint
#print axioms reserved
end ModularCovers.Five
