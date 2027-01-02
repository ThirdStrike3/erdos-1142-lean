import TransversalSearch
import FourMasks

namespace ModularCovers.Cut
open Transversal Four
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

abbrev Seed := Nat × Nat × Nat
abbrev Pages := List (List (List Seed))

def lookup (pages : Pages) (r : Nat) :=
  ((((pages[(r / 65536) % 256]?).getD [])[r / 32 % 2048]?.getD [])[r % 32]?)

-- The upper parametric bound applies to the bit positions, never to the input set.
def edge (book : List Nat) (j : Nat) :=
  ((book[j / 32]?.getD 0) >>> (1152 * (j % 32))) % 2^1152

def IndexOK (book : List Nat) (S : Finset Nat) : Prop :=
  ∀ j < 1809, ∃ p ∈ S, (edge book j).testBit p

def correct (book : List Nat) (es : Edges) : Prop :=
  es.length = 1809 ∧ es.zipIdx.all (fun r => (edge book r.2) == bits r.1) = true

theorem index_ok {book es S} (ok : correct book es) (hits : Hits S es) :
    IndexOK book S := by
  intro j hj
  have lt : j < es.length := by rwa [ok.1]
  have m : (es[j],j) ∈ es.zipIdx :=
    List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_some_iff.mpr ⟨lt,rfl⟩)
  have eq : edge book j = bits es[j] := beq_iff_eq.mp (List.all_eq_true.mp ok.2 _ m)
  obtain ⟨p,hp,a⟩ := hits _ (List.getElem_mem ..)
  exact ⟨p,a,eq.symm ▸ (bits_spec _ _).mpr hp⟩

def subset (x y : Nat) : Bool := x &&& y == x

theorem included {x y p} (inc : subset x y) (h : Nat.testBit x p) : Nat.testBit y p := by
  have v := congrArg (fun b : Nat => b.testBit p) (beq_iff_eq.mp inc)
  simpa [Nat.testBit_and,h] using v

def pack (book : List Nat) (yes no : Nat) : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | k+1, seen, c =>
    let e := edge book (c % 2048 % 1809)
    e &&& yes == 0 && (subset e no ||
      (subset (e &&& seen) no && pack book yes no k (seen ||| e) (c >>> 11)))

theorem disjoint {x y : Nat} (h : x &&& y = 0) {p} (m : x.testBit p) :
    y.testBit p = false := by
  have z := congrArg (fun t : Nat => t.testBit p) h
  simpa [Nat.testBit_and,m] using z

theorem pack_sound {book : List Nat} {yes no k seen c : Nat} {R : Finset Nat}
    (chk : pack book yes no k seen c) (lt : R.card < k)
    (exc : ∀ p ∈ R, no.testBit p = false)
    (hits : ∀ j < 1809, edge book j &&& yes = 0 → subset (edge book j &&& seen) no →
      ∃ p ∈ R, (edge book j).testBit p) : False := by
  induction k generalizing R seen c with
  | zero => omega
  | succ k ih =>
    let j := c % 2048 % 1809
    let e := edge book j
    have hj : j < 1809 := Nat.mod_lt _ (by decide)
    simp only [pack,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at chk
    obtain ⟨hy,all|⟨sep,next⟩⟩ := chk
    · have sub : subset (e &&& seen) no := by
        apply beq_iff_eq.mpr
        apply Nat.eq_of_testBit_eq
        intro p
        simp only [Nat.testBit_and]
        cases v : e.testBit p
        · simp
        · simp [included all v]
      obtain ⟨p,hp,b⟩ := hits j hj hy sub
      exact Bool.false_ne_true ((exc _ hp).symm.trans (included all b))
    obtain ⟨p,hp,b⟩ := hits j hj hy sep
    refine ih (R := R.erase p) next (by rw [Finset.card_erase_of_mem hp]; have := Finset.card_pos.mpr ⟨p,hp⟩; omega)
      (fun q h => exc q (Finset.mem_of_mem_erase h)) ?_
    intro i hi y a
    have s : subset (edge book i &&& seen) no := by
      apply beq_iff_eq.mpr
      apply Nat.eq_of_testBit_eq
      intro q
      simp only [Nat.testBit_and]
      cases v : (edge book i).testBit q <;> cases w : seen.testBit q <;> simp
      exact included a (by simp [Nat.testBit_and,Nat.testBit_or,v,w])
    obtain ⟨q,hq,t⟩ := hits i hi y s
    refine ⟨q,Finset.mem_erase.mpr ⟨?_,hq⟩,t⟩
    rintro rfl
    exact Bool.false_ne_true ((exc _ hq).symm.trans
      (included a (by simp [Nat.testBit_and,Nat.testBit_or,t];exact Or.inr b)))

def check (ans : Edges) (book : List Nat) (pages : Pages) :
    Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _, _ => false
  | fuel+1, k, yes, no, c =>
    let op := c % 4
    if op == 0 then pack book yes no (k+1) 0 (c >>> 2)
    else if op == 1 then
      let p := (c >>> 2) % 2048
      let rest := c >>> 29
      let skip := (c >>> 13) % 65536
      !(yes.testBit p) &&
        check ans book pages fuel (k-1) (yes ||| 2^p) no rest &&
        check ans book pages fuel k yes (no ||| 2^p) (rest >>> skip)
    else if op == 2 then lookup pages (c >>> 2) == some (k,yes,no)
    else ans.any fun a => a.all (yes.testBit ·)

def Solved (ans : Edges) (S : Finset Nat) := ∃ a ∈ ans, ∀ p ∈ a, p ∈ S

def Proved (ans : Edges) (book : List Nat) (z : Seed) : Prop :=
  ∀ {S R : Finset Nat}, IndexOK book S →
    (∀ p, z.2.1.testBit p → p ∈ S) → (∀ p ∈ S, z.2.2.testBit p = false) →
    R.card ≤ z.1 → (∀ p ∈ S, z.2.1.testBit p = false → p ∈ R) →
    Solved ans S

def Valid (ans : Edges) (book : List Nat) (pages : Pages) :=
  ∀ layer ∈ pages, ∀ page ∈ layer, ∀ z ∈ page, Proved ans book z

theorem referenced {ans book pages r z} (h : Valid ans book pages)
    (m : lookup pages r = some z) : Proved ans book z := by
  unfold lookup at m
  cases a : pages[(r / 65536) % 256]? with
  | none => simp [a] at m
  | some layer =>
    cases b : layer[r / 32 % 2048]? with
    | none => simp [a,b] at m
    | some page =>
      simp only [a,b,Option.getD_some] at m
      exact h _ (List.mem_of_getElem? a) _ (List.mem_of_getElem? b) _ (List.mem_of_getElem? m)

theorem sound {ans book pages fuel k yes no c} (h : Valid ans book pages)
    (ok : check ans book pages fuel k yes no c) : Proved ans book (k,yes,no) := by
  induction fuel generalizing k yes no c with
  | zero => simp [check] at ok
  | succ fuel ih =>
    intro S R hits pos neg sz cover
    dsimp only at pos neg sz cover
    rw [check] at ok
    dsimp only at ok
    split at ok
    · let T := R ∩ S
      have le : T.card < k+1 := Nat.lt_succ_of_le ((Finset.card_le_card Finset.inter_subset_left).trans sz)
      refine False.elim (pack_sound ok le (fun p hp => neg p (Finset.mem_inter.mp hp).2) ?_)
      intro j hj e _
      obtain ⟨p,hp,b⟩ := hits j hj
      exact ⟨p,Finset.mem_inter.mpr ⟨cover p hp (disjoint e b),hp⟩,b⟩
    · split at ok
      · let p := (c >>> 2) % 2048
        simp only [Bool.and_eq_true,Bool.not_eq_true'] at ok
        obtain ⟨⟨unset,left⟩,right⟩ := ok
        by_cases mem : p ∈ S
        · have m := cover _ mem unset
          refine ih left (S := S) (R := R.erase p) hits ?_ neg ?_ ?_
          · intro q hq
            simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hq
            rcases hq with e|e
            · exact pos _ e
            · simpa [p,e] using mem
          · rw [Finset.card_erase_of_mem m]; omega
          · intro q hq v
            simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_false_iff,decide_eq_false_iff_not] at v
            exact Finset.mem_erase.mpr ⟨by unfold p;omega,cover q hq v.1⟩
        · refine ih right (S := S) (R := R) hits pos ?_ sz cover
          intro q hq
          have ne : q ≠ p := by rintro rfl; contradiction
          simp [Nat.testBit_or,neg q hq,Ne.symm ne,p]
      · split at ok
        · exact referenced h (beq_iff_eq.mp ok) hits pos neg sz cover
        · obtain ⟨a,ha,w⟩ := List.any_eq_true.mp ok
          exact ⟨a,ha,fun p hp => pos p (List.all_eq_true.mp w p hp)⟩

end ModularCovers.Cut
