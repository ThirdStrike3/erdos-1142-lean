import TripleCases

namespace ModularCovers.TestBound
open Periodic

def Active (b : Nat) (ps : List Nat) (s : Slot) : Prop :=
  ∀ j, Hit s j → ∃ p ∈ ps, Four.Hit b p j ∧ ∃ i ≤ 9, Four.Hit b p i

def Pass (ts : List Nat) (b : Nat) (ss : List Slot) (rest : List Nat) : Prop :=
  ∀ i ∈ ts, (∃ s ∈ ss, Hit s i) ∨ ∃ p ∈ rest, Four.Hit b p i

def Done (b : Nat) (ps : List Nat) : Prop :=
  ∀ j, 10 ≤ j → ∃ p ∈ ps, Four.Hit b p j ∧ ∃ i ≤ 9, Four.Hit b p i

theorem finish {b : Nat} {ps : List Nat} {ss : List Slot}
    (act : ∀ s ∈ ss, Active b ps s) (ok : allLate ss) : Done b ps := by
  intro j hj
  obtain ⟨s,hs,h⟩ := late_sound ok hj
  exact act s hs j h

variable {ts : List Nat}

theorem missing {b i : Nat} {ss : List Slot} {rest : List Nat}
    (pass : Pass ts b ss rest) (hi : i ∈ ts) (no : gap ss i) :
    ∃ p ∈ rest, Four.Hit b p i := by
  rcases pass i hi with ⟨s,hs,h⟩|yes
  · have hit : ss.any (fun t => test t i) = true :=
      List.any_eq_true.mpr ⟨s,hs,(test_iff _ _).mpr h⟩
    unfold gap at no
    rw [hit] at no
    contradiction
  · exact yes

theorem shift {b p : Nat} {ss : List Slot} {rest : List Nat} (h : Pass ts b ss rest) :
    Pass ts b (ss ++ [atPrime b p]) (rest.erase p) := by
  intro i hi
  rcases h i hi with ⟨s,hs,t⟩|⟨q,hq,a⟩
  · exact .inl ⟨s,List.mem_append_left _ hs,t⟩
  by_cases eq : q = p
  · subst q
    exact .inl ⟨_,List.mem_append_right _ (List.mem_singleton_self _),at_iff.mpr a⟩
  · exact .inr ⟨q,(List.mem_erase_of_ne eq).mpr hq,a⟩

theorem final_case {b : Nat} {ps : List Nat} {a v w : Slot} (ok : lastCheck ts a v w)
    (act : ∀ s ∈ [a,v,w], Active b ps s) (pass : Pass ts b [a,v,w] []) : Done b ps := by
  apply finish act
  have h : ts.all (fun j => [a,v,w].any fun s => probe s j) = true := by
    apply List.all_eq_true.mpr
    intro j hj
    rcases pass j hj with ⟨s,hs,x⟩|⟨p,hp,_⟩
    · exact List.any_eq_true.mpr ⟨s,hs,probe_of_hit x⟩
    · simp at hp
  unfold lastCheck at ok
  rw [h] at ok
  exact ok

theorem middle_case {b : Nat} {ps rest : List Nat} {a v : Slot}
    (pr : ∀ p ∈ ps, Nat.Prime p) (small : rest.length ≤ 1) (sub : rest ⊆ ps)
    (ok : middleCheck ts a v) (aa : Active b ps a) (av : Active b ps v)
    (pass : Pass ts b [a,v] rest) : Done b ps := by
  simp only [middleCheck,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  rcases ok with yes|⟨⟨⟨⟨⟨hi,le,hj⟩,mi⟩,mj⟩,key⟩,more⟩
  · exact finish (by simp [aa,av]) yes
  obtain ⟨p,hp,x⟩ := missing pass hi mi
  obtain ⟨q,hq,y⟩ := missing pass hj mj
  have nil : rest.erase p = [] :=
    List.length_eq_zero_iff.mp (by rw [List.length_erase_of_mem hp]; omega)
  have eq : q = p := by
    by_contra ne
    have := (List.mem_erase_of_ne ne).mpr hq
    simp [nil] at this
  subst q
  have mem := joint (pr p (sub hp)) key x y
  have aw : Active b ps (atPrime b p) :=
    fun _ h => ⟨p,sub hp,at_iff.mp h,_,le,x⟩
  have e := shift (p := p) pass
  rw [nil] at e
  exact final_case (List.all_eq_true.mp more _ mem) (by simp [aa,av,aw]) e

theorem start (verified : anchors.all (initial ts) = true) {b : Nat} {ps rest : List Nat} {a : Slot}
    (pr : ∀ p ∈ ps, Nat.Prime p) (small : rest.length ≤ 2) (sub : rest ⊆ ps)
    (ha : a ∈ anchors) (aa : Active b ps a) (pass : Pass ts b [a] rest) : Done b ps := by
  have ok := List.all_eq_true.mp verified a ha
  have usePair (i j p : Nat) (ck : pairCheck ts a i j) (le : i ≤ 9)
      (hp : p ∈ rest) (x : Four.Hit b p i) (y : Four.Hit b p j) : Done b ps := by
    obtain ⟨key,all⟩ := Bool.and_eq_true_iff.mp ck
    have mem := joint (pr p (sub hp)) key x y
    refine middle_case pr (rest := rest.erase p) (by rw [List.length_erase_of_mem hp]; omega)
      (fun _ h => sub (List.mem_of_mem_erase h)) (List.all_eq_true.mp all _ mem) aa
      (fun _ h => ⟨p,sub hp,at_iff.mp h,i,le,x⟩) (shift pass)
  unfold initial at ok
  generalize first a = triple at ok
  obtain ⟨i,j,k⟩ := triple
  simp only [Bool.and_eq_true] at ok
  obtain ⟨⟨⟨all,ij⟩,ik⟩,jk⟩ := ok
  have get (t : Nat) (h : t ∈ [i,j,k]) : t ≤ 9 ∧ ∃ p ∈ rest, Four.Hit b p t := by
    obtain ⟨z,no⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp all t h)
    have e := of_decide_eq_true z
    exact ⟨e.2,missing pass e.1 (by simpa [gap] using no)⟩
  obtain ⟨li,p,hp,x⟩ := get i (by simp)
  obtain ⟨lj,q,hq,y⟩ := get j (by simp)
  obtain ⟨_,r,hr,z⟩ := get k (by simp)
  by_cases h : p = q
  · subst q
    exact usePair i j p ij li hp x y
  by_cases g : p = r
  · subst r
    exact usePair i k p ik li hp x z
  have eq : q = r := by
    have s : q ∈ rest.erase p := (List.mem_erase_of_ne (Ne.symm h)).mpr hq
    have t : r ∈ rest.erase p := (List.mem_erase_of_ne (Ne.symm g)).mpr hr
    by_contra ne
    have m := (List.mem_erase_of_ne ne).mpr s
    have n : (rest.erase p).erase r = [] := List.length_eq_zero_iff.mp (by
      rw [List.length_erase_of_mem t,List.length_erase_of_mem hp]; omega)
    simp [n] at m
  subst r
  exact usePair j k q jk lj hq y z

#print axioms start
end ModularCovers.TestBound
