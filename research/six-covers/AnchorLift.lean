import Mathlib.Data.Nat.Factorial.Basic
import AnchorPattern

namespace ModularCovers.AnchorPattern
open Four

theorem fresh (b M : Nat) :
    ∃ q c : Nat, M < q ∧ q.Prime ∧ q < c ∧ c^2+1 ≡ c [MOD q] ∧
      ∀ p : Nat, 0 < p → p ≤ M → c ≡ b [MOD p] := by
  let a := 2 * M.factorial
  have ha : 2 ≤ a := by have := Nat.factorial_pos M; unfold a; omega
  have hpow : a < a^2 := by
    rw [pow_two]
    have := Nat.mul_le_mul_right a ha
    omega
  obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd (show a^2 - a + 1 ≠ 1 by omega)
  have root : a^2 + 1 ≡ a [MOD q] := by
    have e := (Nat.modEq_zero_iff_dvd.mpr hd).add_right a
    rwa [show a^2 - a + 1 + a = a^2 + 1 by omega, zero_add] at e
  have nd : ¬ q ∣ a := by
    intro h
    have z := Nat.modEq_zero_iff_dvd.mpr h
    have bad := ((z.pow 2).add_right 1).symm.trans (root.trans z)
    change (0^2 + 1) % q = 0 % q at bad
    simp [Nat.mod_eq_of_lt hq.one_lt] at bad
  have gt : M < q := by
    by_contra! h
    exact nd (dvd_mul_of_dvd_right (Nat.dvd_factorial hq.pos h) 2)
  obtain ⟨x,hx,hy⟩ := Nat.chineseRemainder (hq.coprime_iff_not_dvd.mpr nd) a b
  have z : x+a*q ≡ a [MOD q] := Nat.add_mul_modulus_modEq_iff.mpr hx
  have e : x+a*q ≡ b [MOD a] := Nat.add_modulus_mul_modEq_iff.mpr hy
  refine ⟨q,x+a*q,gt,hq,?_,((z.pow 2).add_right 1).trans (root.trans z.symm),?_⟩
  · have := Nat.mul_le_mul_right q ha
    have := hq.pos
    omega
  · exact fun p hp h => e.of_dvd (dvd_mul_of_dvd_right (Nat.dvd_factorial hp h) 2)

theorem transport {b c p j : Nat} (eq : b ≡ c [MOD p]) (h : Hit b p j) :
    Hit c p j := by
  obtain ⟨k,hk,lt,e⟩ := h
  exact ⟨k,hk,lt,((eq.pow j).symm.add_right 1).trans (Nat.ModEq.trans e (eq.pow k))⟩

def Apart (b i j : Nat) : Prop :=
  ∀ p : Nat, p.Prime → Hit b p i → Hit b p j → False

def Bounded (M i j : Nat) : Prop :=
  ∀ p b : Nat, p.Prime → Hit b p i → Hit b p j → p ≤ M

theorem preserve {M b c : Nat} (eq : ∀ p : Nat, 0 < p → p ≤ M → c ≡ b [MOD p])
    {js : List Nat} (bd : js.Pairwise (Bounded M)) (h : js.Pairwise (Apart b)) :
    js.Pairwise (Apart c) := by
  induction js with
  | nil => exact .nil
  | cons j js ih =>
    obtain ⟨a,u⟩ := List.pairwise_cons.mp bd
    obtain ⟨d,v⟩ := List.pairwise_cons.mp h
    refine .cons ?_ (ih u v)
    intro i hi p hp x y
    have e := eq p hp.pos (a i hi p c hp x y)
    exact d i hi p hp (transport e x) (transport e y)

theorem lower {b : Nat} {ps js : List Nat} (sep : js.Pairwise (Apart b))
    (lo : ∀ j ∈ js, 2 ≤ j) (cov : Covers b ps) : js.length ≤ ps.length := by
  have weak : ∀ j ∈ js, ∃ p ∈ ps, 1 < p ∧ Hit b p j := by
    intro j hj
    obtain ⟨p,hp,k,hk,l,e,lt,_⟩ := cov j (lo j hj)
    exact ⟨p,hp,lt,k,hk,l,e⟩
  clear cov lo
  induction js generalizing ps with
  | nil => simp
  | cons i js ih =>
    obtain ⟨p,hp,lt,hi⟩ := weak i (by simp)
    obtain ⟨prime,pr,dv⟩ := Nat.exists_prime_and_dvd (show p ≠ 1 by omega)
    have lift (j : Nat) (h : Hit b p j) : Hit b prime j := by
      obtain ⟨k,hk,l,e⟩ := h
      exact ⟨k,hk,l,Nat.ModEq.of_dvd dv e⟩
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp sep
    have a : js.length ≤ (ps.erase p).length := by
      apply ih tail
      intro j hj
      obtain ⟨q,hq,l,x⟩ := weak j (List.mem_cons_of_mem _ hj)
      have ne : q ≠ p := by
        rintro rfl
        exact first j hj prime pr (lift _ hi) (lift _ x)
      exact ⟨q,(List.mem_erase_of_ne ne).mpr hq,l,x⟩
    rw [List.length_erase_of_mem hp] at a
    have : 0 < ps.length := List.length_pos_of_mem hp
    simp only [List.length_cons]
    omega

#print axioms lower
end ModularCovers.AnchorPattern
