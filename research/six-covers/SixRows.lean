import ModularCovers
import Mathlib.Data.Set.Card
import FastRows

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

private def validRow (code b : Nat) (ps js : List Nat) : Bool :=
  decide (3 ≤ b ∧ ps.length = 6 ∧ ps.Nodup ∧
    (∀ p ∈ ps, Nat.Prime p ∧ p < b) ∧ js.length = 6 ∧ (∀ j ∈ js, 2 ≤ j) ∧
    (js.map (productAt b)).Pairwise fun x y => x.gcd y = 1) &&
  Fast.check (slots b ps) code

private theorem certify {code b : Nat} {ps js : List Nat} (ok : validRow code b ps js) :
    GenuineSix b ps := by
  simp only [validRow, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨hb,len,nd,good,num,low,pairs⟩,pr⟩ := ok
  refine ⟨by omega,len,nd,fun p hp => (good p hp).1,?_,?_⟩
  · intro m hm
    obtain ⟨s,hs,hit⟩ := Fast.sound pr m hm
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


private def goodRow (r : Row) : Prop :=
  GenuineSix r.1 r.2.1 ∧ r.2.2.length = 6 ∧ (∀ j ∈ r.2.2, 2 ≤ j) ∧
    (r.2.2.map (productAt r.1)).Pairwise (fun x y => Nat.gcd x y = 1)

private theorem verifyGroup (rs : List Row) (codes : List Nat)
    (ok : rs.length = codes.length ∧
      (rs.zip codes).all (fun z => validRow z.2 z.1.1 z.1.2.1 z.1.2.2) = true) :
    ∀ r ∈ rs, goodRow r := by
  intro r hr
  obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp hr
  have lt : i < codes.length := ok.1 ▸ hi
  have m : (r,codes[i]) ∈ rs.zip codes := by
    apply List.mem_iff_getElem.mpr
    refine ⟨i,by simp [hi,lt],?_⟩
    simp [e]
  have v := List.all_eq_true.mp ok.2 _ m
  refine ⟨certify v,?_⟩
  simp only [validRow,Bool.and_eq_true,decide_eq_true_eq] at v
  exact v.1.2.2.2.2

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 30000000

private structure Group where
  data : List Row
  proof : ∀ r ∈ data, goodRow r

open Lean Elab Tactic Command in
elab "row_block " name:ident start:num count:num : command => do
  let codes := mkIdent (name.getId.appendAfter "Codes")
  let proof := mkIdent (name.getId.appendAfter "Proof")
  elabCommand (← `(def $name : List Row := by
    run_tac closeMainGoal `rows (toExpr ((parsedRows.drop $start).take $count))))
  elabCommand (← `(private noncomputable def $codes : List Nat := by
    run_tac closeMainGoal `codes (toExpr (List.map (fun r => Fast.encode (slots r.1 r.2.1)) $name))))
  elabCommand (← `(private def $proof : Group :=
    ⟨$name, verifyGroup $name $codes (by decide +kernel)⟩))

row_block block0 0 30
row_block block30 30 30
row_block block60 60 30
row_block block90 90 30
row_block block120 120 30
row_block block150 150 30
row_block block180 180 30
row_block block210 210 30
row_block block240 240 30
row_block block270 270 30
row_block block300 300 30
row_block block330 330 30
row_block block360 360 30
row_block block390 390 30
row_block block420 420 30
row_block block450 450 30
row_block block480 480 30
row_block block510 510 30
row_block block540 540 30
row_block block570 570 30
row_block block600 600 30
row_block block630 630 30
row_block block660 660 30
row_block block690 690 30
row_block block720 720 30
row_block block750 750 30
row_block block780 780 30
row_block block810 810 30
row_block block840 840 30
row_block block870 870 30
row_block block900 900 30
row_block block930 930 30
row_block block960 960 30
row_block block990 990 30
row_block block1020 1020 30
row_block block1050 1050 30
row_block block1080 1080 30
row_block block1110 1110 30
row_block block1140 1140 30
row_block block1170 1170 30
row_block block1200 1200 30
row_block block1230 1230 30
row_block block1260 1260 30
row_block block1290 1290 30
row_block block1320 1320 30
row_block block1350 1350 30
row_block block1380 1380 30
row_block block1410 1410 30
row_block block1440 1440 30
row_block block1470 1470 30
row_block block1500 1500 30
row_block block1530 1530 30
row_block block1560 1560 30
row_block block1590 1590 30
row_block block1620 1620 30
row_block block1650 1650 30
row_block block1680 1680 30
row_block block1710 1710 30
row_block block1740 1740 30
row_block block1770 1770 30
row_block block1800 1800 1

private def groups := [
  block0Proof, block30Proof, block60Proof, block90Proof,
  block120Proof, block150Proof, block180Proof, block210Proof,
  block240Proof, block270Proof, block300Proof, block330Proof,
  block360Proof, block390Proof, block420Proof, block450Proof,
  block480Proof, block510Proof, block540Proof, block570Proof,
  block600Proof, block630Proof, block660Proof, block690Proof,
  block720Proof, block750Proof, block780Proof, block810Proof,
  block840Proof, block870Proof, block900Proof, block930Proof,
  block960Proof, block990Proof, block1020Proof, block1050Proof,
  block1080Proof, block1110Proof, block1140Proof, block1170Proof,
  block1200Proof, block1230Proof, block1260Proof, block1290Proof,
  block1320Proof, block1350Proof, block1380Proof, block1410Proof,
  block1440Proof, block1470Proof, block1500Proof, block1530Proof,
  block1560Proof, block1590Proof, block1620Proof, block1650Proof,
  block1680Proof, block1710Proof, block1740Proof, block1770Proof,
  block1800Proof]

def rows := groups.flatMap Group.data
def edges := rows.map fun r => r.2.1

theorem rowCount : rows.length = 1801 := by decide +kernel

theorem row_facts {r : Row} (hr : r ∈ rows) :
    GenuineSix r.1 r.2.1 ∧ r.2.2.length = 6 ∧ (∀ j ∈ r.2.2, 2 ≤ j) ∧
      (r.2.2.map (productAt r.1)).Pairwise (fun x y => Nat.gcd x y = 1) := by
  obtain ⟨g,_,m⟩ := List.mem_flatMap.mp hr
  exact g.proof _ m

theorem all_genuine : ∀ ps ∈ edges, ∃ b, GenuineSix b ps := by
  intro ps h
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
  exact ⟨r.1,(row_facts hr).1⟩

#print axioms all_genuine
end ModularCovers.Six
