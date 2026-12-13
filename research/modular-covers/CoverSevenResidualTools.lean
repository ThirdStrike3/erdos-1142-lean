import CoverFiveProgression
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

namespace ModularCovers

theorem residual_prime_in_factors {p : Nat} (hp : p.Prime) (xs : List Nat)
    (primes : ∀ x ∈ xs, x.Prime) (h : (p : Int) ∣ (xs.prod : Int)) : p ∈ xs := by
  have hd : p ∣ xs.prod := by exact_mod_cast h
  induction xs with
  | nil => exact (hp.not_dvd_one hd).elim
  | cons x xs ih =>
    rcases hp.dvd_mul.mp (show p ∣ x * xs.prod from hd) with hx | htail
    · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp
        (primes x (by simp))).mp hx))
    · exact List.mem_cons.mpr (Or.inr (ih (fun y hy => primes y (by simp [hy]))
        (by exact_mod_cast htail) htail))

theorem residual_lin_dvd {p a c u v r : Int} (ha : p ∣ a) (hc : p ∣ c)
    (he : u*a + v*c = r) : p ∣ r :=
  he ▸ Int.dvd_add (Int.dvd_mul_of_dvd_right ha) (Int.dvd_mul_of_dvd_right hc)

theorem residual_root {p b r : Nat} {a c u v w : Int} (hr : r < p)
    (ha : (p : Int) ∣ a) (hc : (p : Int) ∣ c)
    (he : u*a + v*c - (p : Int)*w = (b : Int) - (r : Int)) : b % p = r := by
  have hd : (p : Int) ∣ u*a + v*c - (p : Int)*w := Int.dvd_sub (Int.dvd_add (Int.dvd_mul_of_dvd_right ha)
    (Int.dvd_mul_of_dvd_right hc)) (dvd_mul_right (p : Int) w)
  rw [he] at hd
  have hm := Nat.modEq_iff_dvd.mpr hd
  change r % p = b % p at hm
  exact hm.symm.trans (Nat.mod_eq_of_lt hr)

end ModularCovers
