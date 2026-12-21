import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.PrimesCongruentOne
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring
import CoverUnbounded
import CoverSevenVariable

namespace ModularCovers

theorem lift_primes (q N : Nat) (r : Nat → Nat) :
    ∃ b ≥ N, ∀ p : Nat, p.Prime → p ≤ q → b ≡ r p [MOD p] := by
  let S := (Finset.range (q+1)).filter Nat.Prime
  have prime {p} (h : p ∈ S) := (Finset.mem_filter.mp h).2
  obtain ⟨x, hx⟩ := Nat.chineseRemainderOfFinset
    (fun p => r p + N * (p-1)) id S (fun _ h => (prime h).ne_zero)
    (fun _ hp _ ht hne =>
      (Nat.coprime_primes (prime hp) (prime ht)).mpr hne)
  refine ⟨x + N, by omega, fun p hp hle => ?_⟩
  have h := (hx p (Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hle), hp⟩)).add_right N
  change x + N ≡ r p + N * (p-1) + N [MOD p] at h
  rwa [Nat.add_assoc, ← Nat.mul_succ,
    show (p-1).succ = p by have := hp.pos; omega,
    Nat.modEq_add_mul_modulus_iff] at h

theorem lift_5_11_q {q a : Nat} (hq : q.Prime) (h : 11 < q)
    (root : a^2 + 1 ≡ a [MOD q]) (N : Nat) :
    ∃ b > N, q ≤ b ∧ b % 5 = 2 ∧ b % 11 = 2 ∧
      b^2 + 1 ≡ b [MOD q] ∧
      ∀ p : Nat, p.Prime → p < q → p ≠ 5 → p ≠ 11 → p ∣ b := by
  obtain ⟨b, hb, H⟩ := lift_primes q (q+N)
    (fun p => if p = q then a else if p = 5 ∨ p = 11 then 2 else 0)
  have ha : b ≡ a [MOD q] := by simpa using H q hq le_rfl
  refine ⟨b, by omega, by omega, ?_, ?_,
    (((ha.pow 2).add_right 1).trans root).trans ha.symm, ?_⟩
  · simpa [Nat.ModEq, show 5 ≠ q by omega] using H 5 (by decide) (by omega)
  · simpa [Nat.ModEq, show 11 ≠ q by omega] using H 11 (by decide) (by omega)
  · intro p hp lt h5 h11
    simpa [lt.ne, h5, h11, Nat.modEq_zero_iff_dvd] using H p hp lt.le


theorem order_six_root {q : ℕ} (hq : q.Prime)
    (h : q ≡ 1 [MOD 6]) :
    ∃ a : ℕ, a < q ∧ orderOf (a : ZMod q) = 6 ∧
      a^2 + 1 ≡ a [MOD q] := by
  letI : Fact q.Prime := ⟨hq⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard
    (α := (ZMod q)ˣ)
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      Nat.totient_prime hq] at hg
  change q % 6 = 1 % 6 at h
  have hq2 := hq.two_le
  let x : ZMod q := ↑(g ^ (orderOf g / 6))
  have hx : orderOf x = 6 := by
    rw [show x = Units.coeHom (ZMod q) (g ^ (orderOf g / 6))
          from rfl,
        orderOf_injective (Units.coeHom _) Units.val_injective]
    exact orderOf_pow_orderOf_div (by omega) (by omega)
  have ne : x ^ 3 - 1 ≠ 0 := by
    intro e
    have d := orderOf_dvd_of_pow_eq_one (sub_eq_zero.mp e)
    rw [hx] at d
    exact absurd d (by decide)
  have np : x + 1 ≠ 0 := by
    intro e
    have d := orderOf_dvd_of_pow_eq_one (show x ^ 2 = 1 by
      rw [eq_neg_of_add_eq_zero_left e]
      simp)
    rw [hx] at d
    exact absurd d (by decide)
  have eq : x^2 + 1 = x := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp
      (show (x^3 - 1) * (x + 1) * (x^2 + 1 - x) = 0 from
        calc
          _ = x^6 - 1 := by ring
          _ = 0 := by rw [← hx, pow_orderOf_eq_one, sub_self]
      )).resolve_left (mul_ne_zero ne np)
  refine ⟨x.val, x.val_lt, by simpa using hx, ?_⟩
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  simpa using eq

theorem unbounded_six (N : ℕ) :
    ∃ q : ℕ, q.Prime ∧ N < q ∧ q ≡ 1 [MOD 6] :=
  Nat.exists_prime_gt_modEq_one N (by decide)


/-- If a prime divides the base it cannot witness a positive exponent.
Removing such inert primes leaves at least three primes at a genuine base. -/
theorem forced_three {b x y q : ℕ} (hx : x.Prime) (hy : y.Prime) (hq : q.Prime)
    (noPair : ∀ p r : ℕ, p.Prime → r.Prime → ¬ Covers b [p,r])
    (hv : ∀ p : ℕ, p.Prime → p < q → p ≠ x → p ≠ y → p ∣ b)
    {ps : List ℕ} (bound : ∀ p ∈ ps, p.Prime ∧ p ≤ q) (hc : Covers b ps) :
    x ∈ ps ∧ y ∈ ps ∧ q ∈ ps := by
  have reduce (u v : ℕ) (hu : u.Prime) (hv' : v.Prime)
      (keep : ∀ p ∈ ps, (p = x ∨ p = y ∨ p = q) → p ∈ [u,v]) : False := by
    apply noPair u v hu hv'
    intro j hj
    obtain ⟨p,hp,k,hk,hkj,hm,h1,h2⟩ := hc j hj
    refine ⟨p, keep p hp ?_, k,hk,hkj,hm,h1,h2⟩
    by_contra! h
    obtain ⟨prime,le⟩ := bound p hp
    have zero : b ≡ 0 [MOD p] :=
      Nat.modEq_zero_iff_dvd.mpr (hv p prime (by omega) h.1 h.2.1)
    have bad := ((zero.pow j).add_right 1).symm.trans
      ((show b^j + 1 ≡ b^k [MOD p] from hm).trans (zero.pow k))
    simp [zero_pow (show j ≠ 0 by omega), zero_pow (show k ≠ 0 by omega)] at bad
    change 1 % p = 0 % p at bad
    simp [Nat.mod_eq_of_lt (show 1 < p from prime.one_lt)] at bad
  refine ⟨?_, ?_, ?_⟩
  · by_contra h
    exact reduce y q hy hq (by simp only [List.mem_cons]; grind)
  · by_contra h
    exact reduce x q hx hq (by simp only [List.mem_cons]; grind)
  · by_contra h
    exact reduce x y hx hy (by simp only [List.mem_cons]; grind)


/-- The same optimality certificate works for either pair of small primes. -/
def OptimalAt (b x y q : ℕ) : Prop :=
  q ≤ b ∧ Covers b [x,y,q] ∧
  (∀ p r : ℕ, p.Prime → r.Prime → ¬ Covers b [p,r]) ∧
  (∀ ps : List ℕ, (∀ p ∈ ps, p.Prime ∧ p < q) → ¬ Covers b ps) ∧
  (∀ ps : List ℕ, (∀ p ∈ ps, p.Prime ∧ p ≤ q) → Covers b ps →
    x ∈ ps ∧ y ∈ ps ∧ q ∈ ps) ∧
  (∀ p r s : ℕ, (∀ t ∈ [p,r,s], t.Prime ∧ t ≤ q) → Covers b [p,r,s] →
    ∀ t, t ∈ [p,r,s] ↔ t ∈ [x,y,q])

theorem optimal_of_vanishing {b x y q : ℕ}
    (hx : x.Prime) (hy : y.Prime) (hq : q.Prime)
    (hxy : x < y) (hyq : y < q) (hb : q ≤ b) (hc : Covers b [x,y,q])
    (np : ∀ p r : ℕ, p.Prime → r.Prime → ¬ Covers b [p,r])
    (hv : ∀ p : ℕ, p.Prime → p < q → p ≠ x → p ≠ y → p ∣ b) :
    OptimalAt b x y q := by
  have force := @forced_three b x y q hx hy hq np hv
  refine ⟨hb, hc, np, ?_, fun ps => force (ps := ps), ?_⟩
  · intro ps bound cover
    have hit := (force (ps := ps) (fun p hp => ⟨(bound p hp).1, (bound p hp).2.le⟩) cover).2.2
    exact (lt_irrefl q) (bound q hit).2
  · intro p r s bound cover t
    obtain ⟨a,c,d⟩ := force bound cover
    simp only [List.mem_cons, List.not_mem_nil, or_false] at a c d ⊢
    grind

theorem prescribed_optimal_prime {q : ℕ} (hq : q.Prime) (h : 11 < q)
    (hc : q ≡ 1 [MOD 6]) (N : ℕ) : ∃ b > N, OptimalAt b 5 11 q := by
  obtain ⟨a, _, _, root⟩ := order_six_root hq hc
  obtain ⟨b, hN, hb, h5, h11, hr, hv⟩ := lift_5_11_q hq h root N
  exact ⟨b, hN, optimal_of_vanishing (by decide) (by decide) hq (by decide) h hb
    (covers_5_11_q h hb h5 h11 hr)
    (fun _ _ hp ht => no_pair_for_unbounded_family (by omega) h hp ht hv) hv⟩

theorem unbounded_optimal_prime (M : ℕ) :
    ∃ q > M, q.Prime ∧ 11 < q ∧ q ≡ 1 [MOD 6] ∧ ∀ N : ℕ, ∃ b > N, OptimalAt b 5 11 q := by
  obtain ⟨q, hq, h, hc⟩ := unbounded_six (M + 11)
  exact ⟨q, by omega, hq, by omega, hc, prescribed_optimal_prime hq (by omega) hc⟩

#print axioms prescribed_optimal_prime
#print axioms unbounded_optimal_prime

/-- A prime divisor of A³ − A + 1 escapes all primes up to M + 13. -/
theorem large_cubic_root (M : ℕ) :
    ∃ q > M + 13, q.Prime ∧ ∃ a : ℕ, a^3 + 1 ≡ a [MOD q] := by
  let a := 2 * Nat.factorial (M+13)
  have ha : 2 ≤ a := by
    have := Nat.factorial_pos (M+13)
    unfold a
    omega
  have hpow : a < a^3 := by
    simpa using (pow_lt_pow_right₀ (show 1 < a by omega) (show 1 < (3 : ℕ) by decide))
  obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd (show a^3 - a + 1 ≠ 1 by omega)
  have root : a^3 + 1 ≡ a [MOD q] := by
    have e := (Nat.modEq_zero_iff_dvd.mpr hd).add_right a
    rwa [show a^3 - a + 1 + a = a^3 + 1 by omega, zero_add] at e
  refine ⟨q, ?_, hq, a, root⟩
  by_contra! le
  have z : a ≡ 0 [MOD q] :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right (Nat.dvd_factorial hq.pos le) 2)
  have bad := ((z.pow 3).add_right 1).symm.trans (root.trans z)
  change (0^3 + 1) % q = 0 % q at bad
  simp [Nat.mod_eq_of_lt hq.one_lt] at bad

theorem unbounded_without_five (M : ℕ) :
    ∃ q > M, q.Prime ∧ 13 < q ∧ ∀ N : ℕ, ∃ b > N, OptimalAt b 7 13 q := by
  obtain ⟨q,hq,hp,a,root⟩ := large_cubic_root M
  refine ⟨q, by omega, hp, by omega, ?_⟩
  intro N
  obtain ⟨b,hb,H⟩ := lift_primes q (q+N)
    (fun p => if p = q then a else if p = 7 then 3 else if p = 13 then 2 else 0)
  have ha : b ≡ a [MOD q] := by simpa using H q hp le_rfl
  have h7 : b % 7 = 3 := by
    simpa [Nat.ModEq, show 7 ≠ q by omega] using H 7 (by decide) (by omega)
  have h13 : b % 13 = 2 := by
    simpa [Nat.ModEq, show 13 ≠ q by omega] using H 13 (by decide) (by omega)
  have hv : ∀ p : ℕ, p.Prime → p < q → p ≠ 7 → p ≠ 13 → p ∣ b := by
    intro p prime lt x y
    simpa [lt.ne, x, y, Nat.modEq_zero_iff_dvd] using H p prime lt.le
  refine ⟨b, by omega, optimal_of_vanishing (by decide) (by decide) hp
    (by decide) (by omega) (by omega) ?_ ?_ hv⟩
  · apply (covers_seven_thirteen_iff (by omega) (.inl h7) (by simp [h13])).mpr
    have hr := (((ha.pow 3).add_right 1).trans root).trans ha.symm
    have hh : b^1 * b ≤ b^3 := by
      rw [← pow_succ]
      exact Nat.pow_le_pow_right (by omega) (by decide)
    have hm := Nat.mul_le_mul_left b (show 3 ≤ b by omega)
    rw [pow_one] at hh
    exact ⟨1, by decide, by decide, by simpa using hr, hp.one_lt, by rw [pow_one]; omega⟩
  · intro p r prime prime' cover
    have z := Nat.mod_eq_zero_of_dvd (hv 5 (by decide) (by omega) (by decide) (by decide))
    rcases two_base (by omega) prime prime' cover with h | h
    · simp [Base35] at h
      have e := Nat.mod_mod_of_dvd b (by decide : 5 ∣ 15)
      rcases h with h | h <;> rw [h,z] at e <;> contradiction
    · simp [Base57] at h
      have e := Nat.mod_mod_of_dvd b (by decide : 5 ∣ 35)
      rcases h with h | h | h | h <;> rw [h,z] at e <;> contradiction

#print axioms unbounded_without_five

end ModularCovers
