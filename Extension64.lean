import Certificate52
import Certificate53
import Certificate59
import Certificate61

namespace Sieve

theorem dvd2317696095 {n : Nat} (h : Clear n) (lo : 2^52+53 < n) : 2317696095 ∣ n :=
  Nat.Coprime.mul_dvd_of_dvd_of_dvd (m:=43730115) (n:=53) (by decide)
    (dvd43730115 h (by omega)) (dvd53 h lo)

theorem dvd136744069605 {n : Nat} (h : Clear n) (lo : 2^58+59 < n) : 136744069605 ∣ n :=
  Nat.Coprime.mul_dvd_of_dvd_of_dvd (m:=2317696095) (n:=59) (by decide)
    (dvd2317696095 h (by omega)) (dvd59 h lo)

theorem dvd8341388245905 {n : Nat} (h : Clear n) (lo : 2^60+61 < n) : 8341388245905 ∣ n :=
  Nat.Coprime.mul_dvd_of_dvd_of_dvd (m:=136744069605) (n:=61) (by decide)
    (dvd136744069605 h (by omega)) (dvd61 h lo)

/-- The two consecutive multiples around 2^52 straddle the whole bridge. -/
theorem bridge52 {n : Nat} (lo : 2^52 < n) (hi : n ≤ 2^52+53) : ¬ 43730115 ∣ n := by
  rintro ⟨i, rfl⟩
  omega

theorem exclude64 {n : Nat} (h : Clear n) (lo : 105 < n) (hi : n ≤ 2^64) : False := by
  by_cases old : n ≤ 2^52
  · exact exclude52 h lo old
  by_cases bridge : n ≤ 2^52+53
  · exact bridge52 (by omega) bridge (dvd43730115 h (by omega))
  by_cases first : n ≤ 2^58+59
  · obtain ⟨i, rfl⟩ := dvd2317696095 h (by omega)
    exact cover53 i (by omega) (by omega) h
  by_cases second : n ≤ 2^60+61
  · obtain ⟨i, rfl⟩ := dvd136744069605 h (by omega)
    exact cover59 i (by omega) (by omega) h
  obtain ⟨i, rfl⟩ := dvd8341388245905 h (by omega)
  exact cover61 i (by omega) (by omega) h

#print axioms dvd53
#print axioms dvd59
#print axioms dvd61
#print axioms bridge52
#print axioms exclude64

end Sieve
