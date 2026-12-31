import Mathlib.Data.Nat.ChineseRemainder
import SpecialPairs
import SixReplacement

namespace ModularCovers.Six
open AnchorPattern Four

private def parse : List Nat → List Periodic.Slot
  | p::x::l => (x,p)::parse l
  | _ => []

private def parsedRows : List (List Periodic.Slot) := (((include_str "residues.txt").splitOn "\n").map fun s =>
  parse ((s.trimAscii.toString.splitOn " ").filterMap String.toNat?)).filter (!·.isEmpty)

-- Reify the input only. All properties of these rows are proved below.
open Lean Elab Tactic in
def specialRows : List (List Periodic.Slot) := by
  run_tac closeMainGoal `specialRows (toExpr parsedRows)

def specialEdges := specialRows.map fun ss => ss.map Prod.snd

private def residue (ss : List Periodic.Slot) (p : Nat) : Nat :=
  if p ∈ ss.map Prod.snd then ((ss.find? fun s => s.2 == p).getD (0,0)).1 else 0

private def readyExtra (ss : List Periodic.Slot) : Prop :=
  ss.length = 5 ∧ (ss.map Prod.snd).Nodup ∧
  (∀ s ∈ ss, Nat.Prime s.2 ∧ s.2 ≤ bigBound ∧ residue ss s.2 = s.1 ∧
    indices.Pairwise (fun i j => (Periodic.test s i && Periodic.test s j) = false)) ∧
  Periodic.check ((4,13)::ss) 200 = true

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem specialVerified : specialRows.length = 8 ∧
    ∀ ss ∈ specialRows, readyExtra ss := by
  unfold readyExtra
  decide +kernel

#print axioms specialVerified

private theorem prescribe (M : Nat) (r : Nat → Nat) :
    ∃ b, ∀ p : Nat, p.Prime → p ≤ M → b ≡ r p [MOD p] := by
  let S := (Finset.range (M+1)).filter Nat.Prime
  have prime {p} (h : p ∈ S) := (Finset.mem_filter.mp h).2
  obtain ⟨x,hx⟩ := Nat.chineseRemainderOfFinset r id S (fun _ h => (prime h).ne_zero)
    (fun _ hp _ ht hne => (Nat.coprime_primes (prime hp) (prime ht)).mpr hne)
  exact ⟨x, fun p hp h => hx p (Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le h),hp⟩)⟩

private theorem nozero {p i : Nat} (hp : p.Prime) : ¬ Hit 0 p i := by
  rintro ⟨k,hk,lt,e⟩
  simp [zero_pow hk.ne',zero_pow (by omega : i ≠ 0),Nat.mod_eq_of_lt hp.one_lt] at e

private theorem distinct {M : Nat} (bd : indices.Pairwise (Bounded M)) {ss : List Periodic.Slot} {b : Nat}
    (eq : ∀ p : Nat, p.Prime → p ≤ M → b ≡ residue ss p [MOD p])
    (dis : ∀ s ∈ ss, residue ss s.2 = s.1 ∧
      indices.Pairwise (fun i j => (Periodic.test s i && Periodic.test s j) = false)) :
    indices.Pairwise (Apart b) := by
  have combine (js : List Nat) (bd : js.Pairwise (Bounded M))
      (ds : ∀ s ∈ ss, js.Pairwise (fun i j => (Periodic.test s i && Periodic.test s j) = false)) :
      js.Pairwise (Apart b) := by
    induction js with
    | nil => exact .nil
    | cons i js ih =>
      obtain ⟨first,rest⟩ := List.pairwise_cons.mp bd
      refine .cons ?_ (ih rest fun s hs => (List.pairwise_cons.mp (ds s hs)).2)
      intro j hj p hp hi h
      have e := eq p hp (first j hj p b hp hi h)
      by_cases mem : p ∈ ss.map Prod.snd
      · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp mem
        rw [(dis s hs).1] at e
        have x := (Periodic.test_iff s i).mpr (transport e hi)
        have y := (Periodic.test_iff s j).mpr (transport e h)
        have z := (List.pairwise_cons.mp (ds s hs)).1 j hj
        simp [x,y] at z
      · have z : residue ss p = 0 := by simp [residue,mem]
        rw [z] at e
        exact nozero hp (transport e hi)
  exact combine indices bd fun s hs => (dis s hs).2

theorem special_hits {S : Set Nat} {N : Nat} (bound : ∀ p ∈ S, p ≤ N)
    (u : ∀ c qs, GenuineSix c qs → ∃ p ∈ qs, p ∈ S) :
    ∀ e ∈ specialEdges, ∃ p ∈ e, p ∈ S := by
  intro e he
  obtain ⟨ss,hss,rfl⟩ := List.mem_map.mp he
  obtain ⟨size,nd,pr,ok⟩ := specialVerified.2 ss hss
  obtain ⟨M,leM,bd⟩ := special_pairs
  obtain ⟨b,eq⟩ := prescribe M (residue ss)
  refine forced (b := b) (js := indices) bound u (by simp [size]) nd ?_ ?_
    (by decide) (by decide) bd (distinct bd eq fun s hs => (pr s hs).2.2)
  · intro p hp
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hp
    exact (pr s hs).1
  · intro j hj
    obtain ⟨s,hs,h⟩ := Periodic.check_sound ok j hj
    rcases List.mem_cons.mp hs with rfl|hs
    · exact .inl ((exact_pattern (b := 4) (p := 13) (by decide) (by decide) (by decide)).mp h)
    · obtain ⟨hp,le,a,_⟩ := pr s hs
      have z := eq _ hp (le.trans leM)
      rw [a] at z
      exact .inr ⟨s.2,List.mem_map.mpr ⟨s,hs,rfl⟩,transport z.symm h⟩

#print axioms special_hits
end ModularCovers.Six
