import EndpointOptimal
import EndpointRigidity
import EndpointTwenty

namespace ModularCovers.TestBound
open Endpoints

/-- With maximal exponent fixed at N, can every other exponent be at most M? -/
def secondBound (proper : Bool) (k N M : Nat) : Prop :=
  ∃ T : Finset Nat, Sufficient proper T ∧ T.card ≤ k ∧ N ∈ T ∧
    ∀ j ∈ T, j ≤ N ∧ (j = N ∨ j ≤ M)

theorem second18 (proper : Bool) (M : Nat) :
    secondBound proper 18 1876875 M ↔ 13833 ≤ M := by
  constructor
  · rintro ⟨T,ok,sz,_,hi⟩
    obtain ⟨_,y,hy,le,lt⟩ := rigidity18 ok sz fun j hj => (hi j hj).1
    exact le.trans ((hi y hy).2.resolve_left lt.ne)
  intro h
  obtain ⟨ok,sz,_⟩ := optimal proper
  refine ⟨optimalTests,ok,sz.le,List.mem_toFinset.mpr (by decide : 1876875 ∈ tests),?_⟩
  have lim : ∀ i ∈ tests, i ≤ 1876875 ∧ (i = 1876875 ∨ i ≤ 13833) := by decide
  intro j hj
  obtain ⟨a,b⟩ := lim j (List.mem_toFinset.mp hj)
  exact ⟨a,b.imp_right (fun t => t.trans h)⟩

theorem second19 (proper : Bool) (M : Nat) :
    secondBound proper 19 27405 M ↔ 22737 ≤ M := by
  constructor
  · rintro ⟨T,ok,sz,_,hi⟩
    obtain ⟨_,hy,_⟩ := rigidity19 ok sz fun j hj => (hi j hj).1
    exact (hi _ hy).2.resolve_left (by decide)
  intro h
  obtain ⟨ok,sz,lim⟩ := nineteen proper
  refine ⟨_,ok,sz.le,List.mem_toFinset.mpr (by decide : 27405 ∈ tests19),?_⟩
  have b : ∀ i ∈ tests19, i = 27405 ∨ i ≤ 22737 := by decide
  intro j hj
  have m := List.mem_toFinset.mp hj
  exact ⟨lim j m,(b j m).imp_right (fun t => t.trans h)⟩

theorem second20 (proper : Bool) (M : Nat) :
    secondBound proper 20 4125 M ↔ 1827 ≤ M := by
  constructor
  · rintro ⟨T,ok,sz,_,hi⟩
    by_contra! small
    have forced := rigidity20 ok sz fun j hj =>
      (hi j hj).2.imp_right (fun t => t.trans small.le)
    exact (Nat.not_le_of_lt small) ((hi _ forced.2.1).2.resolve_left (by decide))
  intro h
  obtain ⟨ok,sz,lim⟩ := twenty proper
  refine ⟨_,ok,sz.le,List.mem_toFinset.mpr (by decide : 4125 ∈ tests20),?_⟩
  have b : ∀ i ∈ tests20, i = 4125 ∨ i ≤ 1827 := by decide
  intro j hj
  have m := List.mem_toFinset.mp hj
  exact ⟨lim j m,(b j m).imp_right (fun t => t.trans h)⟩

#print axioms second18
#print axioms second19
#print axioms second20
end ModularCovers.TestBound
