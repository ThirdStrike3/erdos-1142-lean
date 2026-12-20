import PowerRelations
import Mathlib.NumberTheory.LucasPrimality

namespace Base4Witness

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
    (full : modPow a p 38 (p-1) = 1 % p)
    (parts : fs.all (fun q => modPow a p 38 ((p-1)/q) != 1 % p)) : p.Prime := by
  apply lucas_primality p (a : ZMod p)
  · rw [← Nat.cast_pow, ← Nat.cast_one (R := ZMod p), ZMod.natCast_eq_natCast_iff', ← modPow_eq a p 38]
    exact full
  intro q hq hd
  rw [prod] at hd
  have h := List.all_eq_true.mp parts q (contains hq fs hf hd)
  rw [← Nat.cast_pow, ← Nat.cast_one (R := ZMod p), Ne, ZMod.natCast_eq_natCast_iff', ← modPow_eq a p 38]
  simpa using h

-- BEGIN generated certificates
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
private theorem p53 : Nat.Prime 53 := by decide +kernel
private theorem p59 : Nat.Prime 59 := by decide +kernel
private theorem p67 : Nat.Prime 67 := by decide +kernel
private theorem p71 : Nat.Prime 71 := by decide +kernel
private theorem p79 : Nat.Prime 79 := by decide +kernel
private theorem p83 : Nat.Prime 83 := by decide +kernel
private theorem p97 : Nat.Prime 97 := by decide +kernel
private theorem p127 : Nat.Prime 127 := by decide +kernel
private theorem p131 : Nat.Prime 131 := by decide +kernel
private theorem p139 : Nat.Prime 139 := by decide +kernel
private theorem p149 : Nat.Prime 149 := by decide +kernel
private theorem p163 : Nat.Prime 163 := by decide +kernel
private theorem p233 : Nat.Prime 233 := by decide +kernel
private theorem p241 : Nat.Prime 241 := by decide +kernel
private theorem p277 : Nat.Prime 277 := by decide +kernel
private theorem p281 : Nat.Prime 281 := by decide +kernel
private theorem p283 : Nat.Prime 283 := by decide +kernel
private theorem p293 : Nat.Prime 293 := by decide +kernel
private theorem p353 : Nat.Prime 353 := by decide +kernel
private theorem p359 : Nat.Prime 359 := by decide +kernel
private theorem p397 : Nat.Prime 397 := by decide +kernel
private theorem p409 : Nat.Prime 409 := by decide +kernel
private theorem p433 : Nat.Prime 433 := by decide +kernel
private theorem p449 : Nat.Prime 449 := by decide +kernel
private theorem p499 : Nat.Prime 499 := by decide +kernel
private theorem p863 : Nat.Prime 863 := by decide +kernel
private theorem p997 : Nat.Prime 997 := by decide +kernel
private theorem p1109 : Nat.Prime 1109 :=
  certify 1109 2 [2, 2, 277]
    ⟨p2, p2, p277, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p1117 : Nat.Prime 1117 :=
  certify 1117 2 [2, 2, 3, 3, 31]
    ⟨p2, p2, p3, p3, p31, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p1259 : Nat.Prime 1259 :=
  certify 1259 2 [2, 17, 37]
    ⟨p2, p17, p37, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p1459 : Nat.Prime 1459 :=
  certify 1459 3 [2, 3, 3, 3, 3, 3, 3]
    ⟨p2, p3, p3, p3, p3, p3, p3, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p1699 : Nat.Prime 1699 :=
  certify 1699 3 [2, 3, 283]
    ⟨p2, p3, p283, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p1733 : Nat.Prime 1733 :=
  certify 1733 2 [2, 2, 433]
    ⟨p2, p2, p433, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p1873 : Nat.Prime 1873 :=
  certify 1873 10 [2, 2, 2, 2, 3, 3, 13]
    ⟨p2, p2, p2, p2, p3, p3, p13, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p1889 : Nat.Prime 1889 :=
  certify 1889 3 [2, 2, 2, 2, 2, 59]
    ⟨p2, p2, p2, p2, p2, p59, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p1993 : Nat.Prime 1993 :=
  certify 1993 5 [2, 2, 2, 3, 83]
    ⟨p2, p2, p2, p3, p83, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p2557 : Nat.Prime 2557 :=
  certify 2557 2 [2, 2, 3, 3, 71]
    ⟨p2, p2, p3, p3, p71, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p2707 : Nat.Prime 2707 :=
  certify 2707 2 [2, 3, 11, 41]
    ⟨p2, p3, p11, p41, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p2861 : Nat.Prime 2861 :=
  certify 2861 2 [2, 2, 5, 11, 13]
    ⟨p2, p2, p5, p11, p13, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p3989 : Nat.Prime 3989 :=
  certify 3989 2 [2, 2, 997]
    ⟨p2, p2, p997, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p4423 : Nat.Prime 4423 :=
  certify 4423 3 [2, 3, 11, 67]
    ⟨p2, p3, p11, p67, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p4481 : Nat.Prime 4481 :=
  certify 4481 3 [2, 2, 2, 2, 2, 2, 2, 5, 7]
    ⟨p2, p2, p2, p2, p2, p2, p2, p5, p7, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p4987 : Nat.Prime 4987 :=
  certify 4987 2 [2, 3, 3, 277]
    ⟨p2, p3, p3, p277, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p5179 : Nat.Prime 5179 :=
  certify 5179 2 [2, 3, 863]
    ⟨p2, p3, p863, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p11177 : Nat.Prime 11177 :=
  certify 11177 3 [2, 2, 2, 11, 127]
    ⟨p2, p2, p2, p11, p127, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p13309 : Nat.Prime 13309 :=
  certify 13309 6 [2, 2, 3, 1109]
    ⟨p2, p2, p3, p1109, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p24151 : Nat.Prime 24151 :=
  certify 24151 6 [2, 3, 5, 5, 7, 23]
    ⟨p2, p3, p5, p5, p7, p23, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p31223 : Nat.Prime 31223 :=
  certify 31223 5 [2, 67, 233]
    ⟨p2, p67, p233, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p36697 : Nat.Prime 36697 :=
  certify 36697 5 [2, 2, 2, 3, 11, 139]
    ⟨p2, p2, p2, p3, p11, p139, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p40433 : Nat.Prime 40433 :=
  certify 40433 5 [2, 2, 2, 2, 7, 19, 19]
    ⟨p2, p2, p2, p2, p7, p19, p19, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p43313 : Nat.Prime 43313 :=
  certify 43313 3 [2, 2, 2, 2, 2707]
    ⟨p2, p2, p2, p2, p2707, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p50023 : Nat.Prime 50023 :=
  certify 50023 3 [2, 3, 3, 7, 397]
    ⟨p2, p3, p3, p7, p397, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p67429 : Nat.Prime 67429 :=
  certify 67429 2 [2, 2, 3, 3, 1873]
    ⟨p2, p2, p3, p3, p1873, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p86627 : Nat.Prime 86627 :=
  certify 86627 2 [2, 43313]
    ⟨p2, p43313, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p299357 : Nat.Prime 299357 :=
  certify 299357 2 [2, 2, 67, 1117]
    ⟨p2, p2, p67, p1117, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p304709 : Nat.Prime 304709 :=
  certify 304709 2 [2, 2, 17, 4481]
    ⟨p2, p2, p17, p4481, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p418909 : Nat.Prime 418909 :=
  certify 418909 2 [2, 2, 3, 7, 4987]
    ⟨p2, p2, p3, p7, p4987, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p500231 : Nat.Prime 500231 :=
  certify 500231 14 [2, 5, 50023]
    ⟨p2, p5, p50023, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p724531 : Nat.Prime 724531 :=
  certify 724531 10 [2, 3, 5, 24151]
    ⟨p2, p3, p5, p24151, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p797551 : Nat.Prime 797551 :=
  certify 797551 3 [2, 3, 5, 5, 13, 409]
    ⟨p2, p3, p5, p5, p13, p409, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p1818451 : Nat.Prime 1818451 :=
  certify 1818451 2 [2, 3, 3, 3, 3, 5, 5, 449]
    ⟨p2, p3, p3, p3, p3, p5, p5, p449, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p2582171 : Nat.Prime 2582171 :=
  certify 2582171 2 [2, 5, 149, 1733]
    ⟨p2, p5, p149, p1733, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p5484763 : Nat.Prime 5484763 :=
  certify 5484763 2 [2, 3, 3, 304709]
    ⟨p2, p3, p3, p304709, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p12411019 : Nat.Prime 12411019 :=
  certify 12411019 2 [2, 3, 3, 241, 2861]
    ⟨p2, p3, p3, p241, p2861, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p16756361 : Nat.Prime 16756361 :=
  certify 16756361 3 [2, 2, 2, 5, 418909]
    ⟨p2, p2, p2, p5, p418909, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p62671151 : Nat.Prime 62671151 :=
  certify 62671151 11 [2, 5, 5, 31, 40433]
    ⟨p2, p5, p5, p31, p40433, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p116061391 : Nat.Prime 116061391 :=
  certify 116061391 6 [2, 3, 3, 3, 5, 83, 5179]
    ⟨p2, p3, p3, p3, p5, p83, p5179, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p151474643 : Nat.Prime 151474643 :=
  certify 151474643 2 [2, 11, 23, 299357]
    ⟨p2, p11, p23, p299357, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p1638254509 : Nat.Prime 1638254509 :=
  certify 1638254509 6 [2, 2, 3, 11, 12411019]
    ⟨p2, p2, p3, p11, p12411019, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p3671954281 : Nat.Prime 3671954281 :=
  certify 3671954281 19 [2, 2, 2, 3, 3, 5, 2557, 3989]
    ⟨p2, p2, p2, p3, p3, p5, p2557, p3989, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p21297333193 : Nat.Prime 21297333193 :=
  certify 21297333193 5 [2, 2, 2, 3, 97, 293, 31223]
    ⟨p2, p2, p2, p3, p97, p293, p31223, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p106352456429 : Nat.Prime 106352456429 :=
  certify 106352456429 2 [2, 2, 36697, 724531]
    ⟨p2, p2, p36697, p724531, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p144253871579 : Nat.Prime 144253871579 :=
  certify 144253871579 2 [2, 1459, 4423, 11177]
    ⟨p2, p1459, p4423, p11177, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p195793479131 : Nat.Prime 195793479131 :=
  certify 195793479131 2 [2, 5, 79, 2861, 86627]
    ⟨p2, p5, p79, p2861, p86627, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p208678381019 : Nat.Prime 208678381019 :=
  certify 208678381019 2 [2, 29, 31, 116061391]
    ⟨p2, p29, p31, p116061391, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p211899606491 : Nat.Prime 211899606491 :=
  certify 211899606491 2 [2, 5, 11, 13, 149, 499, 1993]
    ⟨p2, p5, p11, p13, p149, p499, p1993, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p212704912859 : Nat.Prime 212704912859 :=
  certify 212704912859 2 [2, 106352456429]
    ⟨p2, p106352456429, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p212906239451 : Nat.Prime 212906239451 :=
  certify 212906239451 2 [2, 5, 5, 19, 281, 797551]
    ⟨p2, p5, p5, p19, p281, p797551, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p212956571099 : Nat.Prime 212956571099 :=
  certify 212956571099 2 [2, 1699, 62671151]
    ⟨p2, p1699, p62671151, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p212969154011 : Nat.Prime 212969154011 :=
  certify 212969154011 2 [2, 5, 31, 41, 1259, 13309]
    ⟨p2, p5, p31, p41, p1259, p13309, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p212972299739 : Nat.Prime 212972299739 :=
  certify 212972299739 2 [2, 11, 23, 163, 2582171]
    ⟨p2, p11, p23, p163, p2582171, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p212973086171 : Nat.Prime 212973086171 :=
  certify 212973086171 2 [2, 5, 13, 1638254509]
    ⟨p2, p5, p13, p1638254509, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p212973282779 : Nat.Prime 212973282779 :=
  certify 212973282779 2 [2, 53, 83, 359, 67429]
    ⟨p2, p53, p83, p359, p67429, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p212973331931 : Nat.Prime 212973331931 :=
  certify 212973331931 2 [2, 5, 21297333193]
    ⟨p2, p5, p21297333193, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p212973344219 : Nat.Prime 212973344219 :=
  certify 212973344219 2 [2, 31, 1889, 1818451]
    ⟨p2, p31, p1889, p1818451, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p212973347291 : Nat.Prime 212973347291 :=
  certify 212973347291 2 [2, 5, 11, 353, 5484763]
    ⟨p2, p5, p11, p353, p5484763, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p212973348059 : Nat.Prime 212973348059 :=
  certify 212973348059 2 [2, 19, 37, 151474643]
    ⟨p2, p19, p37, p151474643, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p212973348251 : Nat.Prime 212973348251 :=
  certify 212973348251 2 [2, 5, 5, 5, 13, 131, 500231]
    ⟨p2, p5, p5, p5, p13, p131, p500231, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p212973348299 : Nat.Prime 212973348299 :=
  certify 212973348299 2 [2, 29, 3671954281]
    ⟨p2, p29, p3671954281, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
private theorem p212973348311 : Nat.Prime 212973348311 :=
  certify 212973348311 11 [2, 5, 31, 41, 16756361]
    ⟨p2, p5, p31, p41, p16756361, trivial⟩
    (by rfl) (by decide +kernel) (by decide +kernel)
-- END generated certificates

theorem strict : PowerRelations.Strict 4 212973348315 := by
  refine ⟨by decide, ?_⟩
  intro k hk ht
  have upper : k < 19 := by
    by_contra! h
    have le := Nat.pow_le_pow_right (by decide : 0 < 4) h
    exact (by decide : ¬ 4^19 < 212973348315) (lt_of_le_of_lt le ht)
  have cases :
      k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨
      k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨
      k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact p212973348311
  · exact p212973348299
  · exact p212973348251
  · exact p212973348059
  · exact p212973347291
  · exact p212973344219
  · exact p212973331931
  · exact p212973282779
  · exact p212973086171
  · exact p212972299739
  · exact p212969154011
  · exact p212956571099
  · exact p212906239451
  · exact p212704912859
  · exact p211899606491
  · exact p208678381019
  · exact p195793479131
  · exact p144253871579

theorem relaxed : PowerRelations.Relaxed 4 212973348315 :=
  ⟨strict.1, fun k hk ht => Or.inl (strict.2 k hk ht)⟩

end Base4Witness

#print axioms Base4Witness.strict
#print axioms Base4Witness.relaxed
