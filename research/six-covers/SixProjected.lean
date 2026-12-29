import SixReplacement

namespace ModularCovers.Six
open Four AnchorPattern
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

private def lines := ((include_str "joint.txt").splitOn "\n").map fun s => s.trimAscii.toString
private def primes := ((lines.headD "").splitOn " ").filterMap String.toNat?
private def parse (s : String) := (s.splitOn " ").filterMap String.toInt?
private def tables := lines.tail.filterMap fun s =>
  let parts := s.splitOn ";"
  match ((parts.headD "").splitOn " ").filterMap String.toNat? with
  | [j,h] =>
    let cs := parts.tail.map fun c =>
      let t := c.splitOn ":"
      (parse (t.headD ""), parse (t[1]?.getD ""))
    some ((j,h),(List.range (j-1)).map fun i => (cs.drop (i*(h-1))).take (h-1))
  | _ => none

private def keys := tables.map Prod.fst

abbrev Row := Nat × List Nat × List Nat

def anchor (r : Row) : Option Nat :=
  if r.2.2.contains 2 then
    r.2.1.find? fun p => decide (7 < p ∧ (r.1^2+1)%p = r.1%p)
  else none

def project (r : Row) := match anchor r with
  | none => r.2.1
  | some p => r.2.1.erase p

def projected := rows.map project

private def ready (r : Row) : Prop :=
  ∀ p ∈ (anchor r).toList, p ∈ r.2.1 ∧ 7 < p ∧ (r.1^2+1)%p = r.1%p ∧
    r.2.2.Pairwise (fun i j => (i,j) ∈ keys)

private theorem checked :
    (∀ p ∈ primes, Nat.Prime p ∧ p ≤ 20593) ∧
    (∀ t ∈ tables, tableOK primes t.1.1 t.1.2 t.2 = true) ∧
    (rows.filter fun r => (anchor r).isSome).length = 1457 ∧
    (∀ r ∈ rows, ready r) := by
  unfold ready
  native_decide

private theorem bounded {i j : Nat} (h : (i,j) ∈ keys) : Bounded 20593 i j := by
  obtain ⟨⟨⟨x,y⟩,cs⟩,ht,e⟩ := List.mem_map.mp h
  change (x,y) = (i,j) at e
  cases e
  intro p b hp a c
  have mem := joint_of_table cs (fun q hq => (checked.1 q hq).1)
    (checked.2.1 _ ht) hp a c
  exact (checked.1 _ mem).2

private theorem divides {b p j : Nat} (h : Hit b p j) : p ∣ productAt b j := by
  obtain ⟨k,hk,hkj,eq⟩ := h
  refine dvd_trans (Nat.dvd_of_mod_eq_zero
    (Nat.sub_mod_eq_zero_of_mod_eq eq)) (List.dvd_prod ?_)
  exact List.mem_map.mpr ⟨k-1,List.mem_range.mpr (by omega),by rw [Nat.sub_add_cancel hk]⟩

theorem projected_hits {S : Set Nat} {N : Nat} (bound : ∀ p ∈ S, p ≤ N)
    (u : ∀ c qs, GenuineSix c qs → ∃ p ∈ qs, p ∈ S) :
    ∀ e ∈ projected, ∃ p ∈ e, p ∈ S := by
  intro e he
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp he
  obtain ⟨gen,num,lo,pairs⟩ := row_facts hr
  have ok := checked.2.2.2 _ hr
  unfold project
  cases eq : anchor r with
  | none => exact u _ _ gen
  | some p =>
    obtain ⟨mem,big,root,js⟩ := ok p (by simp [eq])
    obtain ⟨_,len,nd,pr,cov,_⟩ := gen
    have a := remove_anchor cov (pr p mem) big root
    refine forced bound u (by rw [List.length_erase_of_mem mem,len]) (nd.erase p)
      (fun q hq => pr q (List.mem_of_mem_erase hq)) a num lo
      (M := 20593) (js.imp fun h => bounded h) ?_
    have sep := List.pairwise_map.mp pairs
    apply sep.imp
    intro i j h q prime hi hj
    have dv := Nat.dvd_gcd (divides hi) (divides hj)
    change Nat.gcd (productAt r.1 i) (productAt r.1 j) = 1 at h
    rw [h] at dv
    exact prime.not_dvd_one dv

#print axioms projected_hits
end ModularCovers.Six
