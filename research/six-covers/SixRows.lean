import ModularCovers
import Mathlib.Data.Set.Card
import PeriodicSlots

namespace ModularCovers.Six
open Periodic
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def GenuineSix (b : Nat) (ps : List Nat) : Prop :=
  2 ≤ b ∧ ps.length = 6 ∧ ps.Nodup ∧ (∀ p ∈ ps, Nat.Prime p) ∧
  Covers b ps ∧ ∀ qs : List Nat, Covers b qs → 6 ≤ qs.length

def productAt (b j : Nat) :=
  ((List.range (j-1)).map fun i => b^j+1-b^(i+1)).prod

private theorem factor {b : Nat} {qs : List Nat} (hc : Covers b qs)
    {j : Nat} (hj : 2 ≤ j) : ∃ p ∈ qs, 1 < p ∧ p ∣ productAt b j := by
  obtain ⟨p,hp,k,hk,hkj,eq,lt,_⟩ := hc j hj
  refine ⟨p,hp,lt,dvd_trans (Nat.dvd_of_mod_eq_zero
    (Nat.sub_mod_eq_zero_of_mod_eq eq)) (List.dvd_prod ?_)⟩
  exact List.mem_map.mpr ⟨k-1,List.mem_range.mpr (by omega),by rw [Nat.sub_add_cancel hk]⟩

private theorem separate {qs : List Nat} (xs : List Nat)
    (hits : ∀ x ∈ xs, ∃ p ∈ qs, 1 < p ∧ p ∣ x)
    (pairs : xs.Pairwise fun x y => Nat.gcd x y = 1) :
    ∃ ws : List Nat, ws.length = xs.length ∧ ws.Nodup ∧
      ∀ p ∈ ws, p ∈ qs ∧ ∃ x ∈ xs, p ∣ x := by
  induction xs with
  | nil => exact ⟨[],by simp⟩
  | cons x xs ih =>
    obtain ⟨p,hp,lt,d⟩ := hits x (by simp)
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp pairs
    obtain ⟨ws,len,nd,sub⟩ := ih (fun y h => hits y (by simp [h])) tail
    have fresh : p ∉ ws := by
      intro h
      obtain ⟨_,y,hy,dy⟩ := sub p h
      have dv := Nat.dvd_gcd d dy
      rw [head y hy, Nat.dvd_one] at dv
      omega
    refine ⟨p::ws,by simp [len],List.nodup_cons.mpr ⟨fresh,nd⟩,?_⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl|h
    · exact ⟨hp,x,by simp,d⟩
    · obtain ⟨a,y,hy,dy⟩ := sub _ h
      exact ⟨a,y,by simp [hy],dy⟩


def slots (b : Nat) (ps : List Nat) : List Slot := ps.map fun p => (b%p,p)

theorem hits_iff (b p j : Nat) : Hit (b%p,p) j ↔
    ∃ k, 0 < k ∧ k < j ∧ b^j+1 ≡ b^k [MOD p] := by
  have e := Nat.mod_modEq b p
  constructor
  · rintro ⟨k,hk,lt,h⟩
    exact ⟨k,hk,lt,((e.pow j).symm.add_right 1).trans (h.trans (e.pow k))⟩
  · rintro ⟨k,hk,lt,h⟩
    exact ⟨k,hk,lt,((e.pow j).add_right 1).trans (h.trans (e.pow k).symm)⟩

private def validRow (b : Nat) (ps js : List Nat) : Bool :=
  decide (3 ≤ b ∧ ps.length = 6 ∧ ps.Nodup ∧
    (∀ p ∈ ps, Nat.Prime p ∧ p < b) ∧ js.length = 6 ∧ (∀ j ∈ js, 2 ≤ j) ∧
    (js.map (productAt b)).Pairwise fun x y => x.gcd y = 1) &&
  Periodic.check (slots b ps) (ps.foldl max 0)

private theorem certify {b : Nat} {ps js : List Nat} (ok : validRow b ps js) :
    GenuineSix b ps := by
  simp only [validRow, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨hb,len,nd,good,num,low,pairs⟩,pr⟩ := ok
  refine ⟨by omega,len,nd,fun p hp => (good p hp).1,?_,?_⟩
  · intro m hm
    obtain ⟨s,hs,hit⟩ := Periodic.check_sound pr m hm
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hs
    obtain ⟨u,hu,lt,e⟩ := (hits_iff b p m).mp hit
    refine ⟨p,hp,u,hu,lt,e,(good p hp).1.one_lt,?_⟩
    have a : b ≤ b^u := by
      simpa using Nat.pow_le_pow_right (by omega : 0 < b) (show 1 ≤ u from hu)
    have c : b^(u+1) ≤ b^m := Nat.pow_le_pow_right (by omega) lt
    rw [pow_succ] at c
    have := Nat.mul_le_mul_left (b^u) hb
    have := (good p hp).2
    omega
  · intro qs hc
    have hits : ∀ x ∈ js.map (productAt b), ∃ p ∈ qs, 1 < p ∧ p ∣ x := by
      intro x hx
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
      exact factor hc (low j hj)
    obtain ⟨ws,size,nodup,sub⟩ := separate _ hits pairs
    have inc : ws.toFinset ⊆ qs.toFinset :=
      fun p hp => List.mem_toFinset.mpr (sub p (List.mem_toFinset.mp hp)).1
    have h := Finset.card_le_card inc
    rw [List.toFinset_card_of_nodup nodup,size,List.length_map,num] at h
    exact h.trans qs.toFinset_card_le

private def readRows (s : String) : List (Nat × List Nat × List Nat) :=
  (s.splitOn "\n").filterMap fun line =>
    match (line.trimAscii.toString.splitOn " ").filterMap String.toNat? with
    | b :: data => some (b, data.take 6, data.drop 6)
    | [] => none

private def parsedRows : List (Nat × List Nat × List Nat) :=
  readRows (include_str "witnesses.txt") ++
  readRows (include_str "extended.txt") ++
  readRows (include_str "additional.txt")

abbrev Row := Nat × List Nat × List Nat

open Lean Elab Tactic Command in
elab "row_block " name:ident start:num : command => do
  elabCommand (← `(def $name : List Row := by
    run_tac closeMainGoal `rows (toExpr (((parsedRows.drop $start).take 100)))))

row_block block0 0
row_block block100 100
row_block block200 200
row_block block300 300
row_block block400 400
row_block block500 500
row_block block600 600
row_block block700 700
row_block block800 800
row_block block900 900
row_block block1000 1000
row_block block1100 1100
row_block block1200 1200
row_block block1300 1300
row_block block1400 1400
row_block block1500 1500
row_block block1600 1600
row_block block1700 1700
row_block block1800 1800

def rows := List.flatten [block0, block100, block200, block300, block400, block500, block600, block700, block800, block900, block1000, block1100, block1200, block1300, block1400, block1500, block1600, block1700, block1800]

def edges := rows.map fun r => r.2.1

theorem verified : rows.length = 1801 ∧
    rows.all (fun r => validRow r.1 r.2.1 r.2.2) = true := by native_decide

theorem row_facts {r : Nat × List Nat × List Nat} (hr : r ∈ rows) :
    GenuineSix r.1 r.2.1 ∧ r.2.2.length = 6 ∧ (∀ j ∈ r.2.2, 2 ≤ j) ∧
      (r.2.2.map (productAt r.1)).Pairwise (fun x y => Nat.gcd x y = 1) := by
  have v := List.all_eq_true.mp verified.2 r hr
  refine ⟨certify v,?_⟩
  simp only [validRow,Bool.and_eq_true,decide_eq_true_eq] at v
  exact v.1.2.2.2.2

theorem all_genuine : ∀ ps ∈ edges, ∃ b, GenuineSix b ps := by
  intro ps h
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
  exact ⟨r.1,certify (List.all_eq_true.mp verified.2 r hr)⟩

#print axioms all_genuine
end ModularCovers.Six
