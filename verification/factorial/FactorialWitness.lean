import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Data.Nat.Factorial.Basic

namespace FactorialWitness
-- Each step halves the exponent. The fallback keeps the identity valid for all inputs.
private def modPow (a p : ℕ) : ℕ → ℕ → ℕ
  | 0, e => a ^ e % p
  | t+1, e => (modPow a p t (e / 2) ^ 2 * a ^ (e % 2)) % p

private theorem modPow_eq (a p t e : ℕ) : modPow a p t e = a ^ e % p := by
  induction t generalizing e with
  | zero => rfl
  | succ t ih =>
    rw [modPow, ih, Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod, ← pow_mul, ← pow_add,
        Nat.div_add_mod' e 2]

private def factorsPrime : List ℕ → Prop
  | [] => True
  | q :: qs => q.Prime ∧ factorsPrime qs

private theorem contains {q : ℕ} (hq : q.Prime) (fs : List ℕ)
    (hf : factorsPrime fs) (hd : q ∣ fs.prod) : q ∈ fs := by
  induction fs with
  | nil => exact (hq.not_dvd_one hd).elim
  | cons r rs ih =>
    rw [factorsPrime] at hf
    rw [List.prod_cons, hq.dvd_mul] at hd
    exact List.mem_cons.mpr (hd.imp (Nat.prime_dvd_prime_iff_eq hq hf.1).mp (ih hf.2))

private theorem certify (p a : ℕ) (fs : List ℕ) (hf : factorsPrime fs)
    (prod : p - 1 = fs.prod)
    (full : modPow a p 40 (p-1) = 1 % p)
    (parts : fs.all (fun q => modPow a p 40 ((p-1)/q) != 1 % p)) : p.Prime := by
  apply lucas_primality p (a : ZMod p)
  · rw [← Nat.cast_pow, ← Nat.cast_one (R := ZMod p), ZMod.natCast_eq_natCast_iff', ← modPow_eq a p 40]
    exact full
  intro q hq hd
  rw [prod] at hd
  have h := List.all_eq_true.mp parts q (contains hq fs hf hd)
  rw [← Nat.cast_pow, ← Nat.cast_one (R := ZMod p), Ne, ZMod.natCast_eq_natCast_iff', ← modPow_eq a p 40]
  simpa using h


private theorem p2 : Nat.Prime 2 := by decide +kernel
private theorem p3 : Nat.Prime 3 := by decide +kernel
private theorem p5 : Nat.Prime 5 := by decide +kernel
private theorem p7 : Nat.Prime 7 := by decide +kernel
private theorem p11 : Nat.Prime 11 := by decide +kernel
private theorem p13 : Nat.Prime 13 := by decide +kernel
private theorem p17 : Nat.Prime 17 := by decide +kernel
private theorem p19 : Nat.Prime 19 := by decide +kernel
private theorem p23 : Nat.Prime 23 := by decide +kernel
private theorem p29 : Nat.Prime 29 := by decide +kernel
private theorem p31 : Nat.Prime 31 := by decide +kernel
private theorem p37 : Nat.Prime 37 := by decide +kernel
private theorem p41 : Nat.Prime 41 := by decide +kernel
private theorem p43 : Nat.Prime 43 := by decide +kernel
private theorem p47 : Nat.Prime 47 := by decide +kernel
private theorem p61 : Nat.Prime 61 := by decide +kernel
private theorem p79 : Nat.Prime 79 := by decide +kernel
private theorem p83 : Nat.Prime 83 := by decide +kernel
private theorem p89 : Nat.Prime 89 := by decide +kernel
private theorem p101 : Nat.Prime 101 := by decide +kernel
private theorem p103 : Nat.Prime 103 := by decide +kernel
private theorem p127 : Nat.Prime 127 := by decide +kernel
private theorem p151 : Nat.Prime 151 := by decide +kernel
private theorem p157 : Nat.Prime 157 := by decide +kernel
private theorem p167 : Nat.Prime 167 := by decide +kernel
private theorem p179 : Nat.Prime 179 := by decide +kernel
private theorem p181 : Nat.Prime 181 := by decide +kernel
private theorem p199 : Nat.Prime 199 := by decide +kernel
private theorem p227 : Nat.Prime 227 := by decide +kernel
private theorem p229 : Nat.Prime 229 := by decide +kernel
private theorem p239 : Nat.Prime 239 := by decide +kernel
private theorem p269 : Nat.Prime 269 := by decide +kernel
private theorem p271 : Nat.Prime 271 := by decide +kernel
private theorem p293 : Nat.Prime 293 := by decide +kernel
private theorem p313 : Nat.Prime 313 := by decide +kernel
private theorem p379 : Nat.Prime 379 := by decide +kernel
private theorem p397 : Nat.Prime 397 := by decide +kernel
private theorem p433 : Nat.Prime 433 := by decide +kernel
private theorem p443 : Nat.Prime 443 := by decide +kernel
private theorem p449 : Nat.Prime 449 := by decide +kernel
private theorem p457 : Nat.Prime 457 := by decide +kernel
private theorem p613 : Nat.Prime 613 := by decide +kernel
private theorem p647 : Nat.Prime 647 := by decide +kernel
private theorem p719 : Nat.Prime 719 := by decide +kernel
private theorem p761 : Nat.Prime 761 := by decide +kernel
private theorem p809 : Nat.Prime 809 := by decide +kernel
private theorem p1013 : Nat.Prime 1013 :=
  certify 1013 3 [2, 2, 11, 23]
    ⟨p2, p2, p11, p23, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p1069 : Nat.Prime 1069 :=
  certify 1069 6 [2, 2, 3, 89]
    ⟨p2, p2, p3, p89, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p1093 : Nat.Prime 1093 :=
  certify 1093 5 [2, 2, 3, 7, 13]
    ⟨p2, p2, p3, p7, p13, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p1153 : Nat.Prime 1153 :=
  certify 1153 5 [2, 2, 2, 2, 2, 2, 2, 3, 3]
    ⟨p2, p2, p2, p2, p2, p2, p2, p3, p3, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p1259 : Nat.Prime 1259 :=
  certify 1259 2 [2, 17, 37]
    ⟨p2, p17, p37, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p1429 : Nat.Prime 1429 :=
  certify 1429 6 [2, 2, 3, 7, 17]
    ⟨p2, p2, p3, p7, p17, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p1511 : Nat.Prime 1511 :=
  certify 1511 11 [2, 5, 151]
    ⟨p2, p5, p151, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p1523 : Nat.Prime 1523 :=
  certify 1523 2 [2, 761]
    ⟨p2, p761, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p1627 : Nat.Prime 1627 :=
  certify 1627 3 [2, 3, 271]
    ⟨p2, p3, p271, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p1709 : Nat.Prime 1709 :=
  certify 1709 3 [2, 2, 7, 61]
    ⟨p2, p2, p7, p61, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p1759 : Nat.Prime 1759 :=
  certify 1759 6 [2, 3, 293]
    ⟨p2, p3, p293, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p1783 : Nat.Prime 1783 :=
  certify 1783 10 [2, 3, 3, 3, 3, 11]
    ⟨p2, p3, p3, p3, p3, p11, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p1801 : Nat.Prime 1801 :=
  certify 1801 11 [2, 2, 2, 3, 3, 5, 5]
    ⟨p2, p2, p2, p3, p3, p5, p5, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p1993 : Nat.Prime 1993 :=
  certify 1993 5 [2, 2, 2, 3, 83]
    ⟨p2, p2, p2, p3, p83, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p2003 : Nat.Prime 2003 :=
  certify 2003 5 [2, 7, 11, 13]
    ⟨p2, p7, p11, p13, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p2153 : Nat.Prime 2153 :=
  certify 2153 3 [2, 2, 2, 269]
    ⟨p2, p2, p2, p269, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p2297 : Nat.Prime 2297 :=
  certify 2297 5 [2, 2, 2, 7, 41]
    ⟨p2, p2, p2, p7, p41, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p3191 : Nat.Prime 3191 :=
  certify 3191 11 [2, 5, 11, 29]
    ⟨p2, p5, p11, p29, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p3251 : Nat.Prime 3251 :=
  certify 3251 6 [2, 5, 5, 5, 13]
    ⟨p2, p5, p5, p5, p13, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p3347 : Nat.Prime 3347 :=
  certify 3347 2 [2, 7, 239]
    ⟨p2, p7, p239, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p3593 : Nat.Prime 3593 :=
  certify 3593 3 [2, 2, 2, 449]
    ⟨p2, p2, p2, p449, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p3769 : Nat.Prime 3769 :=
  certify 3769 7 [2, 2, 2, 3, 157]
    ⟨p2, p2, p2, p3, p157, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p4001 : Nat.Prime 4001 :=
  certify 4001 3 [2, 2, 2, 2, 2, 5, 5, 5]
    ⟨p2, p2, p2, p2, p2, p5, p5, p5, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p4373 : Nat.Prime 4373 :=
  certify 4373 2 [2, 2, 1093]
    ⟨p2, p2, p1093, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p4421 : Nat.Prime 4421 :=
  certify 4421 3 [2, 2, 5, 13, 17]
    ⟨p2, p2, p5, p13, p17, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p7741 : Nat.Prime 7741 :=
  certify 7741 7 [2, 2, 3, 3, 5, 43]
    ⟨p2, p2, p3, p3, p5, p43, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p9127 : Nat.Prime 9127 :=
  certify 9127 3 [2, 3, 3, 3, 13, 13]
    ⟨p2, p3, p3, p3, p13, p13, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p13859 : Nat.Prime 13859 :=
  certify 13859 2 [2, 13, 13, 41]
    ⟨p2, p13, p13, p41, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p15601 : Nat.Prime 15601 :=
  certify 15601 23 [2, 2, 2, 2, 3, 5, 5, 13]
    ⟨p2, p2, p2, p2, p3, p5, p5, p13, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p20611 : Nat.Prime 20611 :=
  certify 20611 2 [2, 3, 3, 5, 229]
    ⟨p2, p3, p3, p5, p229, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p24007 : Nat.Prime 24007 :=
  certify 24007 17 [2, 3, 4001]
    ⟨p2, p3, p4001, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p26053 : Nat.Prime 26053 :=
  certify 26053 2 [2, 2, 3, 13, 167]
    ⟨p2, p2, p3, p13, p167, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p32159 : Nat.Prime 32159 :=
  certify 32159 7 [2, 7, 2297]
    ⟨p2, p7, p2297, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p34607 : Nat.Prime 34607 :=
  certify 34607 10 [2, 11, 11, 11, 13]
    ⟨p2, p11, p11, p11, p13, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p43579 : Nat.Prime 43579 :=
  certify 43579 2 [2, 3, 3, 3, 3, 269]
    ⟨p2, p3, p3, p3, p3, p269, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p65809 : Nat.Prime 65809 :=
  certify 65809 11 [2, 2, 2, 2, 3, 3, 457]
    ⟨p2, p2, p2, p2, p3, p3, p457, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p78697 : Nat.Prime 78697 :=
  certify 78697 5 [2, 2, 2, 3, 3, 1093]
    ⟨p2, p2, p2, p3, p3, p1093, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p93607 : Nat.Prime 93607 :=
  certify 93607 3 [2, 3, 15601]
    ⟨p2, p3, p15601, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p104953 : Nat.Prime 104953 :=
  certify 104953 5 [2, 2, 2, 3, 4373]
    ⟨p2, p2, p2, p3, p4373, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p113983 : Nat.Prime 113983 :=
  certify 113983 3 [2, 3, 11, 11, 157]
    ⟨p2, p3, p11, p11, p157, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p115811 : Nat.Prime 115811 :=
  certify 115811 2 [2, 5, 37, 313]
    ⟨p2, p5, p37, p313, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p123667 : Nat.Prime 123667 :=
  certify 123667 2 [2, 3, 20611]
    ⟨p2, p3, p20611, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p139339 : Nat.Prime 139339 :=
  certify 139339 2 [2, 3, 3, 7741]
    ⟨p2, p3, p3, p7741, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p163561 : Nat.Prime 163561 :=
  certify 163561 7 [2, 2, 2, 3, 5, 29, 47]
    ⟨p2, p2, p2, p3, p5, p29, p47, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p179173 : Nat.Prime 179173 :=
  certify 179173 2 [2, 2, 3, 3, 3, 3, 7, 79]
    ⟨p2, p2, p3, p3, p3, p3, p7, p79, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p237313 : Nat.Prime 237313 :=
  certify 237313 5 [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 103]
    ⟨p2, p2, p2, p2, p2, p2, p2, p2, p3, p3, p103, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p454409 : Nat.Prime 454409 :=
  certify 454409 3 [2, 2, 2, 79, 719]
    ⟨p2, p2, p2, p79, p719, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p664997 : Nat.Prime 664997 :=
  certify 664997 2 [2, 2, 83, 2003]
    ⟨p2, p2, p83, p2003, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p716693 : Nat.Prime 716693 :=
  certify 716693 2 [2, 2, 179173]
    ⟨p2, p2, p179173, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p786971 : Nat.Prime 786971 :=
  certify 786971 2 [2, 5, 78697]
    ⟨p2, p5, p78697, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p1183213 : Nat.Prime 1183213 :=
  certify 1183213 2 [2, 2, 3, 3, 23, 1429]
    ⟨p2, p2, p3, p3, p23, p1429, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p1234819 : Nat.Prime 1234819 :=
  certify 1234819 11 [2, 3, 3, 3, 13, 1759]
    ⟨p2, p3, p3, p3, p13, p1759, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p1635611 : Nat.Prime 1635611 :=
  certify 1635611 2 [2, 5, 163561]
    ⟨p2, p5, p163561, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p3720251 : Nat.Prime 3720251 :=
  certify 3720251 2 [2, 5, 5, 5, 23, 647]
    ⟨p2, p5, p5, p5, p23, p647, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p3816437 : Nat.Prime 3816437 :=
  certify 3816437 2 [2, 2, 13, 23, 3191]
    ⟨p2, p2, p13, p23, p3191, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p4260457 : Nat.Prime 4260457 :=
  certify 4260457 5 [2, 2, 2, 3, 3, 47, 1259]
    ⟨p2, p2, p2, p3, p3, p47, p1259, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p5906011 : Nat.Prime 5906011 :=
  certify 5906011 2 [2, 3, 5, 11, 11, 1627]
    ⟨p2, p3, p5, p11, p11, p1627, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p15951973 : Nat.Prime 15951973 :=
  certify 15951973 5 [2, 2, 3, 23, 29, 1993]
    ⟨p2, p2, p3, p23, p29, p1993, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p25213301 : Nat.Prime 25213301 :=
  certify 25213301 17 [2, 2, 5, 5, 7, 181, 199]
    ⟨p2, p2, p5, p5, p7, p181, p199, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p25665511 : Nat.Prime 25665511 :=
  certify 25665511 3 [2, 3, 5, 13, 65809]
    ⟨p2, p3, p5, p13, p65809, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p25800949 : Nat.Prime 25800949 :=
  certify 25800949 7 [2, 2, 3, 3, 716693]
    ⟨p2, p2, p3, p3, p716693, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p29762009 : Nat.Prime 29762009 :=
  certify 29762009 3 [2, 2, 2, 3720251]
    ⟨p2, p2, p2, p3720251, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p41292463 : Nat.Prime 41292463 :=
  certify 41292463 7 [2, 3, 29, 237313]
    ⟨p2, p3, p29, p237313, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p42863393 : Nat.Prime 42863393 :=
  certify 42863393 3 [2, 2, 2, 2, 2, 11, 13, 17, 19, 29]
    ⟨p2, p2, p2, p2, p2, p11, p13, p17, p19, p29, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p95711839 : Nat.Prime 95711839 :=
  certify 95711839 6 [2, 3, 15951973]
    ⟨p2, p3, p15951973, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p523196347 : Nat.Prime 523196347 :=
  certify 523196347 3 [2, 3, 3347, 26053]
    ⟨p2, p3, p3347, p26053, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p1002019651 : Nat.Prime 1002019651 :=
  certify 1002019651 3 [2, 3, 5, 5, 1511, 4421]
    ⟨p2, p3, p5, p5, p1511, p4421, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p7458230383 : Nat.Prime 7458230383 :=
  certify 7458230383 3 [2, 3, 29, 42863393]
    ⟨p2, p3, p29, p42863393, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p47262070291 : Nat.Prime 47262070291 :=
  certify 47262070291 17 [2, 3, 5, 101, 1709, 9127]
    ⟨p2, p3, p5, p101, p1709, p9127, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p57633521347 : Nat.Prime 57633521347 :=
  certify 57633521347 3 [2, 3, 3, 17, 1523, 123667]
    ⟨p2, p3, p3, p17, p1523, p123667, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p58664705347 : Nat.Prime 58664705347 :=
  certify 58664705347 2 [2, 3, 3, 13, 13, 29, 664997]
    ⟨p2, p3, p3, p13, p13, p29, p664997, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p58671358027 : Nat.Prime 58671358027 :=
  certify 58671358027 2 [2, 3, 379, 25800949]
    ⟨p2, p3, p379, p25800949, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p264849857683 : Nat.Prime 264849857683 :=
  certify 264849857683 2 [2, 3, 1069, 41292463]
    ⟨p2, p3, p1069, p41292463, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p345801128083 : Nat.Prime 345801128083 :=
  certify 345801128083 2 [2, 3, 57633521347]
    ⟨p2, p3, p57633521347, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p351549147283 : Nat.Prime 351549147283 :=
  certify 351549147283 2 [2, 3, 23, 2153, 1183213]
    ⟨p2, p3, p23, p2153, p1183213, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p351988232083 : Nat.Prime 351988232083 :=
  certify 351988232083 3 [2, 3, 58664705347]
    ⟨p2, p3, p58664705347, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p352024520083 : Nat.Prime 352024520083 :=
  certify 352024520083 2 [2, 3, 47, 293, 4260457]
    ⟨p2, p3, p47, p293, p4260457, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p352027786003 : Nat.Prime 352027786003 :=
  certify 352027786003 2 [2, 3, 1013, 1801, 32159]
    ⟨p2, p3, p1013, p1801, p32159, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p352028108563 : Nat.Prime 352028108563 :=
  certify 352028108563 2 [2, 3, 13, 179, 25213301]
    ⟨p2, p3, p13, p179, p25213301, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p352028143843 : Nat.Prime 352028143843 :=
  certify 352028143843 2 [2, 3, 613, 95711839]
    ⟨p2, p3, p613, p95711839, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p352028148163 : Nat.Prime 352028148163 :=
  certify 352028148163 2 [2, 3, 58671358027]
    ⟨p2, p3, p58671358027, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p352028148763 : Nat.Prime 352028148763 :=
  certify 352028148763 2 [2, 3, 43, 89, 443, 34607]
    ⟨p2, p3, p43, p89, p443, p34607, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p352028148859 : Nat.Prime 352028148859 :=
  certify 352028148859 2 [2, 3, 3, 47, 3593, 115811]
    ⟨p2, p3, p3, p47, p3593, p115811, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p352028148877 : Nat.Prime 352028148877 :=
  certify 352028148877 2 [2, 2, 3, 3, 3, 127, 25665511]
    ⟨p2, p2, p3, p3, p3, p127, p25665511, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p352028148881 : Nat.Prime 352028148881 :=
  certify 352028148881 3 [2, 2, 2, 2, 5, 1153, 3816437]
    ⟨p2, p2, p2, p2, p5, p1153, p3816437, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p763538974063 : Nat.Prime 763538974063 :=
  certify 763538974063 5 [2, 3, 127, 1002019651]
    ⟨p2, p3, p127, p1002019651, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p844490244463 : Nat.Prime 844490244463 :=
  certify 844490244463 5 [2, 3, 113983, 1234819]
    ⟨p2, p3, p113983, p1234819, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p850238263663 : Nat.Prime 850238263663 :=
  certify 850238263663 5 [2, 3, 19, 7458230383]
    ⟨p2, p3, p19, p7458230383, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p850677348463 : Nat.Prime 850677348463 :=
  certify 850677348463 3 [2, 3, 227, 433, 809, 1783]
    ⟨p2, p3, p227, p433, p809, p1783, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p850713636463 : Nat.Prime 850713636463 :=
  certify 850713636463 3 [2, 3, 24007, 5906011]
    ⟨p2, p3, p24007, p5906011, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p850716902383 : Nat.Prime 850716902383 :=
  certify 850716902383 5 [2, 3, 31, 43579, 104953]
    ⟨p2, p3, p31, p43579, p104953, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p850717224943 : Nat.Prime 850717224943 :=
  certify 850717224943 6 [2, 3, 13, 13859, 786971]
    ⟨p2, p3, p13, p13859, p786971, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p850717260223 : Nat.Prime 850717260223 :=
  certify 850717260223 3 [2, 3, 271, 523196347]
    ⟨p2, p3, p271, p523196347, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p850717264543 : Nat.Prime 850717264543 :=
  certify 850717264543 3 [2, 3, 23, 3769, 1635611]
    ⟨p2, p3, p23, p3769, p1635611, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p850717265143 : Nat.Prime 850717265143 :=
  certify 850717265143 3 [2, 3, 313, 3251, 139339]
    ⟨p2, p3, p313, p3251, p139339, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p850717265239 : Nat.Prime 850717265239 :=
  certify 850717265239 3 [2, 3, 3, 47262070291]
    ⟨p2, p3, p3, p47262070291, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p850717265257 : Nat.Prime 850717265257 :=
  certify 850717265257 5 [2, 2, 2, 3, 3, 397, 29762009]
    ⟨p2, p2, p2, p3, p3, p397, p29762009, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p850717265261 : Nat.Prime 850717265261 :=
  certify 850717265261 2 [2, 2, 5, 93607, 454409]
    ⟨p2, p2, p5, p93607, p454409, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)

def Member (n : ℕ) : Prop :=
  2 < n ∧ ∀ m : ℕ, 2 ≤ m → m.factorial < n →
    (n - m.factorial).Prime ∨ n - m.factorial = 1

theorem member352028148883 : Member 352028148883 := by
  refine ⟨by decide, ?_⟩
  intro m hm lt
  left
  have upper : m < 15 := by
    by_contra! h
    exact (by decide +kernel : ¬ Nat.factorial 15 < 352028148883)
      (lt_of_le_of_lt (Nat.factorial_le h) lt)
  have cases : m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12 ∨ m = 13 ∨ m = 14 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact p352028148881
  · exact p352028148877
  · exact p352028148859
  · exact p352028148763
  · exact p352028148163
  · exact p352028143843
  · exact p352028108563
  · exact p352027786003
  · exact p352024520083
  · exact p351988232083
  · exact p351549147283
  · exact p345801128083
  · exact p264849857683

#print axioms member352028148883

theorem member850717265263 : Member 850717265263 := by
  refine ⟨by decide, ?_⟩
  intro m hm lt
  left
  have upper : m < 15 := by
    by_contra! h
    exact (by decide +kernel : ¬ Nat.factorial 15 < 850717265263)
      (lt_of_le_of_lt (Nat.factorial_le h) lt)
  have cases : m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12 ∨ m = 13 ∨ m = 14 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact p850717265261
  · exact p850717265257
  · exact p850717265239
  · exact p850717265143
  · exact p850717264543
  · exact p850717260223
  · exact p850717224943
  · exact p850716902383
  · exact p850713636463
  · exact p850677348463
  · exact p850238263663
  · exact p844490244463
  · exact p763538974063

#print axioms member850717265263

end FactorialWitness
