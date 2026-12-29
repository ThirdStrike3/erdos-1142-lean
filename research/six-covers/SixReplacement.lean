import AnchorLift
import SixRows

namespace ModularCovers.Six
open AnchorPattern Four

/-- A five-prime row that needs only the two anchor progressions. -/
def WithAnchor (b : Nat) (ps : List Nat) : Prop :=
  ∀ j, 2 ≤ j → Pattern j ∨ ∃ p ∈ ps, Hit b p j

theorem remove_anchor {b p : Nat} {ps : List Nat} (cov : Covers b ps)
    (hp : p.Prime) (big : 7 < p) (root : b^2+1 ≡ b [MOD p]) :
    WithAnchor b (ps.erase p) := by
  intro j hj
  obtain ⟨q,hq,k,hk,l,e,_⟩ := cov j hj
  have a : Hit b q j := ⟨k,hk,l,e⟩
  by_cases eq : q = p
  · subst q
    exact .inl ((exact_pattern hp big root).mp a)
  · exact .inr ⟨q,(List.mem_erase_of_ne eq).mpr hq,a⟩

private theorem member_le_sum {p : Nat} {xs : List Nat} (h : p ∈ xs) : p ≤ xs.sum := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with rfl|h
    · omega
    · have := ih h
      omega

theorem replace_anchor {b M : Nat} {ps js : List Nat} (size : ps.length = 5)
    (nd : ps.Nodup) (pr : ∀ p ∈ ps, Nat.Prime p) (cov : WithAnchor b ps)
    (num : js.length = 6) (lo : ∀ j ∈ js, 2 ≤ j)
    (bd : js.Pairwise (Bounded M)) (sep : js.Pairwise (Apart b)) (N : Nat) :
    ∃ q c, N < q ∧ GenuineSix c (q::ps) := by
  let L := M+N+ps.sum+7
  obtain ⟨q,c,lt,prime,hc,root,eq⟩ := fresh b L
  have big : 7 < q := by unfold L at lt; omega
  have small (p : Nat) (hp : p ∈ ps) : p ≤ L := by
    have : p ≤ ps.sum := member_le_sum hp
    unfold L
    omega
  have away : q ∉ ps := fun h => (Nat.not_le_of_lt lt) (small q h)
  have good : ∀ p ∈ q::ps, Nat.Prime p ∧ p ≤ q := by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | h
    · exact ⟨prime,le_rfl⟩
    · exact ⟨pr p h,(small p h).trans lt.le⟩
  refine ⟨q,c,by unfold L at lt; omega,by omega,by simp [size],
    List.nodup_cons.mpr ⟨away,nd⟩,fun p hp => (good p hp).1,?_,?_⟩
  · intro j hj
    obtain ⟨p,hp,k,hk,l,e⟩ : ∃ p ∈ q::ps, Hit c p j := by
      rcases cov j hj with a | ⟨p,hp,h⟩
      · exact ⟨q,by simp,guaranteed root a⟩
      · exact ⟨p,List.mem_cons_of_mem _ hp,transport (eq p (pr p hp).pos (small p hp)).symm h⟩
    obtain ⟨pp,le⟩ := good p hp
    refine ⟨p,hp,k,hk,l,e,pp.one_lt,?_⟩
    have a : c ≤ c^k := by
      simpa using Nat.pow_le_pow_right (by omega : 0 < c) (show 1 ≤ k from hk)
    have d : c^(k+1) ≤ c^j := Nat.pow_le_pow_right (by omega) l
    rw [pow_succ] at d
    have := Nat.mul_le_mul_left (c^k) (show 3 ≤ c by omega)
    omega
  · intro qs h
    have e := preserve (c := c) (fun p hp le => eq p hp (by unfold L; omega)) bd sep
    exact num ▸ lower e lo h

theorem forced {b M N : Nat} {ps js : List Nat} {S : Set Nat}
    (bounded : ∀ p ∈ S, p ≤ N)
    (universal : ∀ c qs, GenuineSix c qs → ∃ p ∈ qs, p ∈ S)
    (size : ps.length = 5) (nd : ps.Nodup) (pr : ∀ p ∈ ps, Nat.Prime p)
    (cov : WithAnchor b ps) (num : js.length = 6) (lo : ∀ j ∈ js, 2 ≤ j)
    (bd : js.Pairwise (Bounded M)) (sep : js.Pairwise (Apart b)) :
    ∃ p ∈ ps, p ∈ S := by
  obtain ⟨q,c,lt,g⟩ := replace_anchor size nd pr cov num lo bd sep N
  obtain ⟨p,hp,h⟩ := universal c _ g
  rcases List.mem_cons.mp hp with rfl|hp
  · exact ((Nat.not_le_of_lt lt) (bounded p h)).elim
  · exact ⟨p,hp,h⟩

#print axioms remove_anchor
#print axioms replace_anchor
#print axioms forced
end ModularCovers.Six
