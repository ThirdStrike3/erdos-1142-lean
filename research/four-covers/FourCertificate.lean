import ModularCovers
import Mathlib.Data.Set.Card

namespace ModularCovers.Four

/-- The quantifier ranges over all lists, including those using other primes.
In fact separation excludes even composite divisors greater than one. -/
def Genuine (b : Nat) (ps : List Nat) : Prop :=
  2 ≤ b ∧ ps.length = 4 ∧ ps.Nodup ∧ (∀ p ∈ ps, Nat.Prime p) ∧
  Covers b ps ∧ ∀ qs : List Nat, (∀ p ∈ qs, Nat.Prime p) → Covers b qs → 4 ≤ qs.length

def Universal (S : Set Nat) : Prop :=
  (∀ p ∈ S, Nat.Prime p) ∧ ∀ b ps, Genuine b ps → ∃ p ∈ ps, p ∈ S

/-- A leaf handles an entire progression. A split partitions its indices modulo d. -/
inductive Tree where
  | leaf (p k : Nat)
  | split (d : Nat) (child : Nat → Tree)

def branch (ts : List Tree) : Tree :=
  .split ts.length (fun i => ts[i]?.getD (.leaf 0 0))

def valid (b : Nat) (ps : List Nat) : Tree → Nat → Nat → Bool
  | .leaf p k, r, t => decide (p ∈ ps ∧ 0 < k ∧ k < r ∧
      (b%p)^t % p = 1 % p ∧ ((b%p)^r + 1) % p = (b%p)^k % p)
  | .split d f, r, t => decide (0 < d) &&
      (List.range d).all fun i => valid b ps (f i) (r+t*i) (t*d)

private theorem sound {b : Nat} {ps : List Nat} (tr : Tree) (r t : Nat)
    (h : valid b ps tr r t) (n : Nat) :
    ∃ p ∈ ps, ∃ k, 0 < k ∧ k < r+t*n ∧ b^(r+t*n)+1 ≡ b^k [MOD p] := by
  induction tr generalizing r t n with
  | leaf p k =>
    rw [valid, decide_eq_true_eq] at h
    obtain ⟨hp,hk,hr,cycle,hit⟩ := h
    have base := Nat.mod_modEq b p
    have e : b^t ≡ 1 [MOD p] := (base.pow t).symm.trans cycle
    have f := (e.pow n).mul_left (b^r)
    rw [one_pow, mul_one, ← pow_mul, ← pow_add] at f
    exact ⟨p,hp,k,hk,by omega, ((f.trans (base.pow r).symm).add_right 1).trans
      (Nat.ModEq.trans hit (base.pow k))⟩
  | split d f ih =>
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.mem_range] at h
    have e := ih (n%d) _ _ (h.2 _ (Nat.mod_lt n h.1)) (n/d)
    rwa [Nat.add_assoc, Nat.mul_assoc, ← Nat.mul_add, Nat.mod_add_div] at e

private def productAt (b j : Nat) :=
  ((List.range (j-1)).map fun i => b^j+1-b^(i+1)).prod

private theorem factor {b : Nat} {qs : List Nat} (hc : Covers b qs)
    {j : Nat} (hj : 2 ≤ j) : ∃ p ∈ qs, 1 < p ∧ p ∣ productAt b j := by
  obtain ⟨p,hp,k,hk,hkj,eq,lt,_⟩ := hc j hj
  refine ⟨p,hp,lt,dvd_trans (Nat.dvd_of_mod_eq_zero
    (Nat.sub_mod_eq_zero_of_mod_eq eq)) (List.dvd_prod ?_)⟩
  exact List.mem_map.mpr ⟨k-1,List.mem_range.mpr (by omega),by rw [Nat.sub_add_cancel hk]⟩

private theorem different {x y p q : Nat} (hc : x.gcd y = 1)
    (hp : 1 < p) (dx : p ∣ x) (dy : q ∣ y) : p ≠ q := by
  rintro rfl
  have h := Nat.dvd_gcd dx dy
  rw [hc, Nat.dvd_one] at h
  omega

def separates (b i j k l : Nat) : Prop :=
  2 ≤ i ∧ 2 ≤ j ∧ 2 ≤ k ∧ 2 ≤ l ∧
  [productAt b i, productAt b j, productAt b k, productAt b l].Pairwise
    (fun x y => Nat.gcd x y = 1)

private theorem lower {b i j k l : Nat} (sep : separates b i j k l)
    {qs : List Nat} (hc : Covers b qs) : 4 ≤ qs.length := by
  obtain ⟨hi,hj,hk,hl,pairs⟩ := sep
  obtain ⟨a,ha,la,da⟩ := factor hc hi
  obtain ⟨c,hc',lc,dc⟩ := factor hc hj
  obtain ⟨d,hd,ld,dd⟩ := factor hc hk
  obtain ⟨e,he,_,de⟩ := factor hc hl
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true] at pairs
  obtain ⟨⟨ac,ad,ae⟩,⟨cd,ce⟩,de'⟩ := pairs
  have nd : [a,c,d,e].Nodup := by
    simp [different ac la da dc, different ad la da dd, different ae la da de,
      different cd lc dc dd, different ce lc dc de, different de'.1 ld dd de]
  have sub : [a,c,d,e].toFinset ⊆ qs.toFinset := by
    intro p h
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> simp [ha,hc',hd,he]
  have h := Finset.card_le_card sub
  rw [List.toFinset_card_of_nodup nd] at h
  exact h.trans qs.toFinset_card_le

theorem certify (b : Nat) (ps : List Nat) (i j k l : Nat) (tr : Tree)
    (base : 3 ≤ b ∧ ps.length = 4 ∧ ps.Nodup ∧
      ps.all (fun p => decide (Nat.Prime p ∧ p < b)))
    (sep : separates b i j k l) (v : valid b ps tr 2 1) : Genuine b ps := by
  obtain ⟨hb,len,nd,all⟩ := base
  have good (p) (hp : p ∈ ps) := of_decide_eq_true (List.all_eq_true.mp all p hp)
  refine ⟨by omega,len,nd,fun p hp => (good p hp).1,?_,fun _ _ hc => lower sep hc⟩
  intro m hm
  have h := sound tr 2 1 v (m-2)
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

end ModularCovers.Four
