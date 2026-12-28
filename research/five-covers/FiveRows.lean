import ModularCovers
import Mathlib.Data.Set.Card
import FiveUnique

namespace ModularCovers.Five
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def GenuineFive (b : Nat) (ps : List Nat) : Prop :=
  2 ≤ b ∧ ps.length = 5 ∧ ps.Nodup ∧ (∀ p ∈ ps, Nat.Prime p) ∧
  Covers b ps ∧ ∀ qs : List Nat, Covers b qs → 5 ≤ qs.length

private def productAt (b j : Nat) :=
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

private def order (b p : Nat) : Nat :=
  ((List.range' 1 p).find? fun i => (b%p)^i % p == 1%p).getD 1

private def leaf (b p r t : Nat) : Bool :=
  let d := order b p
  decide (d ∣ t ∧ (b%p)^d % p = 1%p) &&
    (List.range' 1 (min (r-1) d)).any fun k =>
      decide (((b%p)^(r%d)+1)%p = (b%p)^k%p)

private theorem leaf_sound {b p r t : Nat} (ok : leaf b p r t) (n : Nat) :
    ∃ k, 0 < k ∧ k < r+t*n ∧ b^(r+t*n)+1 ≡ b^k [MOD p] := by
  simp only [leaf, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at ok
  obtain ⟨⟨dvd,cycle⟩,k,mem,eq⟩ := ok
  obtain ⟨i,hi,ei⟩ := List.mem_range'.mp mem
  have base := Nat.mod_modEq b p
  let d := order b p
  have e : b^d ≡ 1 [MOD p] := (base.pow d).symm.trans cycle
  obtain ⟨u,hu⟩ := dvd
  have id : r+t*n = r%d + d*(r/d+u*n) := by
    rw [hu, Nat.mul_add, ← Nat.add_assoc, Nat.mod_add_div, Nat.mul_assoc]
  have f := (e.pow (r/d+u*n)).mul_left (b^(r%d))
  rw [one_pow, mul_one, ← pow_mul, ← pow_add, ← id] at f
  exact ⟨k,by omega,by omega,((f.trans (base.pow _).symm).add_right 1).trans
    (Nat.ModEq.trans eq (base.pow k))⟩

private def splitBy (b t : Nat) (ps : List Nat) :=
  (((ps.map fun p => let d := order b p; d / d.gcd t).filter (1 < ·)).min?).getD 0

private def progress (b : Nat) (ps : List Nat) : Nat → Nat → Nat → Bool
  | 0, r, t => ps.any fun p => leaf b p r t
  | fuel+1, r, t =>
    (ps.any fun p => leaf b p r t) ||
      (let d := splitBy b t ps
       decide (0 < d) && (List.range d).all fun i => progress b ps fuel (r+t*i) (t*d))

private theorem sound {b : Nat} {ps : List Nat} (fuel r t : Nat)
    (ok : progress b ps fuel r t) (n : Nat) :
    ∃ p ∈ ps, ∃ k, 0 < k ∧ k < r+t*n ∧ b^(r+t*n)+1 ≡ b^k [MOD p] := by
  induction fuel generalizing r t n with
  | zero =>
    obtain ⟨p,hp,h⟩ := List.any_eq_true.mp ok
    exact ⟨p,hp,leaf_sound h n⟩
  | succ fuel ih =>
    simp only [progress, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, List.all_eq_true, List.mem_range] at ok
    rcases ok with ⟨p,hp,h⟩ | ⟨pos,all⟩
    · exact ⟨p,hp,leaf_sound h n⟩
    · let d := splitBy b t ps
      have e := ih _ _ (all _ (Nat.mod_lt n pos)) (n/d)
      rwa [Nat.add_assoc, Nat.mul_assoc, ← Nat.mul_add, Nat.mod_add_div] at e

private def validRow (b : Nat) (ps js : List Nat) : Bool :=
  decide (3 ≤ b ∧ ps.length = 5 ∧ ps.Nodup ∧
    (∀ p ∈ ps, Nat.Prime p ∧ p < b) ∧ js.length = 5 ∧ (∀ j ∈ js, 2 ≤ j) ∧
    (js.map (productAt b)).Pairwise fun x y => x.gcd y = 1) &&
  progress b ps 5 2 1

private theorem certify {b : Nat} {ps js : List Nat} (ok : validRow b ps js) :
    GenuineFive b ps := by
  simp only [validRow, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨hb,len,nd,good,num,low,pairs⟩,pr⟩ := ok
  refine ⟨by omega,len,nd,fun p hp => (good p hp).1,?_,?_⟩
  · intro m hm
    have h := sound 5 2 1 pr (m-2)
    rw [one_mul, Nat.add_sub_of_le hm] at h
    obtain ⟨p,hp,u,hu,lt,e⟩ := h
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
    match (line.splitOn " ").filterMap String.toNat? with
    | b :: data => some (b, data.take 5, data.drop 5)
    | [] => none

private def parsedRows :=
  readRows (include_str "strengthened.txt") ++
  readRows (include_str "additional.txt") ++
  readRows (include_str "uniqueness.txt")

open Lean Elab Tactic in
private def rows : List (Nat × List Nat × List Nat) := by
  run_tac closeMainGoal `rows (toExpr parsedRows)

theorem all_genuine : ∀ ps ∈ edges, ∃ b, GenuineFive b ps := by
  have same : rows.map (fun r => r.2.1) = edges := by decide +kernel
  have valid : rows.all (fun r => validRow r.1 r.2.1 r.2.2) = true := by native_decide
  intro ps h
  rw [← same] at h
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
  exact ⟨r.1,certify (List.all_eq_true.mp valid r hr)⟩

#print axioms all_genuine
end ModularCovers.Five
