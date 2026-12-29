import FourBezout
import PeriodicSlots

namespace ModularCovers.Sieve
open Periodic

structure Table where
  i : Nat
  j : Nat
  ps : List Nat
  roots : List Slot
  certs : List (List Four.Cert)

private def tuples : List Nat → List Slot
  | x::p::l => (x,p)::tuples l
  | _ => []

private def ints (s : String) := (s.splitOn " ").filterMap String.toInt?
private def nums (s : String) := (s.splitOn " ").filterMap String.toNat?

def tables : List Table := ((include_str "six-joint.txt").splitOn "\n").filterMap fun s =>
  match s.trimAscii.toString.splitOn ";" with
  | a::b::c::l =>
    let i := (nums a).headD 0
    let j := ((nums a)[1]?).getD 0
    let certs := l.map fun u =>
      let parts := u.splitOn ":"
      (ints (parts.headD ""), ints (parts[1]?.getD ""))
    some ⟨i,j,nums b,tuples (nums c),
      (List.range (i-1)).map fun k => (certs.drop (k*(j-1))).take (j-1)⟩
  | _ => none


set_option maxHeartbeats 100000000 in
private theorem correct : ∀ t ∈ tables, (∀ p ∈ t.ps, Nat.Prime p) ∧
    Four.tableOK t.ps t.i t.j t.certs = true ∧
    (∀ p ∈ t.ps, (List.range p).all (fun x =>
      !(test (x,p) t.i && test (x,p) t.j) || t.roots.contains (x,p)) = true) := by
  native_decide

theorem joint {b p : Nat} {t : Table} (mem : t ∈ tables) (hp : p.Prime)
    (a : Four.Hit b p t.i) (c : Four.Hit b p t.j) : (b%p,p) ∈ t.roots := by
  obtain ⟨pr,ok,r⟩ := correct _ mem
  have h := Four.joint_of_table _ pr ok hp a c
  have e := List.all_eq_true.mp (r _ h) (b%p) (List.mem_range.mpr (Nat.mod_lt b hp.pos))
  have hit (i : Nat) (z : Four.Hit b p i) : test (b%p,p) i = true := by
    obtain ⟨k,hk,lt,d⟩ := z
    have m := Nat.mod_modEq b p
    exact (test_iff _ _).mpr ⟨k,hk,lt,((m.pow i).add_right 1).trans (Nat.ModEq.trans d (m.pow k).symm)⟩
  simpa only [hit _ a,hit _ c,Bool.and_self,Bool.not_true,Bool.false_or,
    List.contains_iff_mem] using e

#print axioms joint
end ModularCovers.Sieve
