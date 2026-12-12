import Extension64
namespace Sieve
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

-- This table is only for the force step. Segment filters retain six-bit fields.
private def forceExponent67 (code r : Nat) : Nat :=
  (code >>> (7*r)) % 128

private def checkForce67 (code : Nat) : Bool :=
  (List.range 67).all fun r =>
    let k := forceExponent67 code r
    decide (r = 0 ∨ (0 < k ∧ k ≤ 66 ∧ r = 2^k % 67))

private def forceCode67 : Nat := 396149110779787108614029586559158112080285533395306634756418023007942833290582240535039239678791882066016601021128080977516297132900857438464

/-- The strict inequality ensures the difference exceeds its divisor. -/
theorem dvd67 {n : Nat} (h : Clear n) (lo : 2^66 + 67 < n) : 67 ∣ n := by
  have ok : checkForce67 forceCode67 := by decide +kernel
  have witness := List.all_eq_true.mp ok (n % 67)
    (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  simp only [decide_eq_true_eq] at witness
  rcases witness with zero | ⟨hk, hK, residue⟩
  · exact Nat.dvd_of_mod_eq_zero zero
  · exact False.elim (h 67 _ (by decide) hk
      (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) hK) 67) lo)
      residue)

-- Removing any of the three witnesses that need seven bits invalidates the table.

example : checkForce67 (forceCode67 - 64 * 2^(7*17)) = false := by
  decide +kernel
example : checkForce67 (forceCode67 - 65 * 2^(7*34)) = false := by
  decide +kernel
example : checkForce67 (forceCode67 - 66 * 2^(7*1)) = false := by
  decide +kernel

-- The threshold itself has the residue for exponent 66 and difference exactly 67.
example : (2^66 + 67 : Nat) % 67 = 2^66 % 67 ∧
    (2^66 + 67 : Nat) - 2^66 = 67 := by decide +kernel

theorem dvd558873012475635 {n : Nat} (h : Clear n) (lo : 2^66 + 67 < n) :
    558873012475635 ∣ n :=
  Nat.Coprime.mul_dvd_of_dvd_of_dvd (m:=8341388245905) (n:=67) (by decide)
    (dvd8341388245905 h (by omega)) (dvd67 h lo)

def filters77 : List Row := [
  ⟨83, 18451568735113277911, 14, 15⟩,
  ⟨101, 2172861044513042342418122551369, 91, 15⟩,
  ⟨107, 22857668244822838609252167691157, 7, 15⟩,
  ⟨2, 2, 1, 21⟩,
  ⟨103, 8380836455856367035149074832489, 83, 15⟩,
  ⟨97, 152076272278209298711361952607, 71, 15⟩,
  ⟨79, 514530376159922758013129, 76, 15⟩,
  ⟨71, 2341131200001827039361, 48, 15⟩,
  ⟨47, 136111353015329, 16, 16⟩,
  ⟨41, 1870503675703, 12, 16⟩,
  ⟨131, 2287227812677126627897416956280192253545, 12, 14⟩,
  ⟨23, 340831, 7, 17⟩,
  ⟨17, 23785, 1, 17⟩,
  ⟨137, 30179077125861480764001735822770558760169, 28, 14⟩,
  ⟨139, 24275542419431484200410056730847958626783, 104, 14⟩,
  ⟨7, 105, 2, 19⟩,
  ⟨149, 124335594061448972668088735814100986199756727, 144, 14⟩,
  ⟨163, 11569846604352891494020477317824680544477115743977, 138, 14⟩,
  ⟨167, 181036178186741594253738608107007721348992699921641, 24, 14⟩,
  ⟨173, 9870349069770143740176845364582511018042665157500799, 165, 14⟩,
  ⟨179, 764723423139348207509405075706565620108434304012229471, 24, 14⟩,
  ⟨181, 538042974983696347272702949078993779152247863270178303, 84, 14⟩,
  ⟨157, 150973986949463105299557990365176873723464377239, 22, 14⟩,
  ⟨109, 531501457272519300525397369654039, 103, 15⟩,
  ⟨191, 3112304623169692224656173642514606263575000213436762843265, 108, 14⟩,
  ⟨193, 2080882754359481875020578969522298977954800150393965686305, 190, 14⟩,
  ⟨43, 1610472158953, 21, 16⟩,
  ⟨197, 200738474456195951136339976970651398525461604789826765307263, 131, 14⟩,
  ⟨199, 690278464432043848511190395262308692371097996103583117515881, 80, 14⟩,
  ⟨227, 213980998840318763242617449381889054129662882687171019404806510822327, 5, 14⟩,
  ⟨229, 826485105330281929352646753446339826930209879808512437838467829054847, 135, 14⟩,
  ⟨239, 160415016500343521039158649236471434886929906552157879447835536300425087, 13, 14⟩,
  ⟨263, 14226581795074923301611159261634124099542269265275185995197239230956771253092073, 95, 13⟩,
  ⟨271, 3642120629151197297680692104296162588131506870590284524353581219339823149464670135, 123, 13⟩]

theorem valid77 : filters77.all (valid 558873012475635 63 132029 2097152) := by
  decide +kernel

private theorem part77_0 : Covered 558873012475635 132029 16909245 :=
  batchCover valid77 132029 [25, 21, 33, 24, 20, 23, 31, 21] (by decide) (by decide +kernel)

private theorem part77_8 : Covered 558873012475635 16909245 33686461 :=
  batchCover valid77 16909245 [23, 21, 22, 28, 22, 23, 29, 33] (by decide) (by decide +kernel)

private theorem part77_16 : Covered 558873012475635 33686461 50463677 :=
  batchCover valid77 33686461 [31, 21, 23, 21, 27, 24, 23, 25] (by decide) (by decide +kernel)

private theorem part77_24 : Covered 558873012475635 50463677 67240893 :=
  batchCover valid77 50463677 [23, 23, 30, 34, 24, 28, 25, 22] (by decide) (by decide +kernel)

private theorem part77_32 : Covered 558873012475635 67240893 84018109 :=
  batchCover valid77 67240893 [27, 22, 25, 26, 26, 22, 20, 22] (by decide) (by decide +kernel)

private theorem part77_40 : Covered 558873012475635 84018109 100795325 :=
  batchCover valid77 84018109 [29, 20, 21, 20, 28, 24, 25, 22] (by decide) (by decide +kernel)

private theorem part77_48 : Covered 558873012475635 100795325 117572541 :=
  batchCover valid77 100795325 [24, 22, 22, 32, 22, 29, 24, 29] (by decide) (by decide +kernel)

private theorem part77_56 : Covered 558873012475635 117572541 134349757 :=
  batchCover valid77 117572541 [22, 28, 29, 24, 23, 25, 24, 22] (by decide) (by decide +kernel)

private theorem part77_64 : Covered 558873012475635 134349757 151126973 :=
  batchCover valid77 134349757 [22, 23, 24, 23, 27, 27, 27, 22] (by decide) (by decide +kernel)

private theorem part77_72 : Covered 558873012475635 151126973 167904189 :=
  batchCover valid77 151126973 [28, 22, 23, 22, 22, 21, 19, 23] (by decide) (by decide +kernel)

private theorem part77_80 : Covered 558873012475635 167904189 184681405 :=
  batchCover valid77 167904189 [23, 20, 23, 27, 25, 22, 27, 23] (by decide) (by decide +kernel)

private theorem part77_88 : Covered 558873012475635 184681405 201458621 :=
  batchCover valid77 184681405 [26, 22, 25, 24, 23, 20, 27, 24] (by decide) (by decide +kernel)

private theorem part77_96 : Covered 558873012475635 201458621 218235837 :=
  batchCover valid77 201458621 [30, 20, 21, 24, 27, 27, 21, 21] (by decide) (by decide +kernel)

private theorem part77_104 : Covered 558873012475635 218235837 235013053 :=
  batchCover valid77 218235837 [23, 21, 23, 29, 23, 26, 22, 30] (by decide) (by decide +kernel)

private theorem part77_112 : Covered 558873012475635 235013053 251790269 :=
  batchCover valid77 235013053 [25, 21, 20, 23, 20, 24, 26, 22] (by decide) (by decide +kernel)

private theorem part77_120 : Covered 558873012475635 251790269 268567485 :=
  batchCover valid77 251790269 [22, 20, 25, 23, 22, 26, 22, 22] (by decide) (by decide +kernel)

private theorem tail77 : Covered 558873012475635 268567485 270393675 :=
  segmentPrefix valid77 22 268567485 270393675 (by decide) (by decide) (by decide +kernel)

theorem cover77 : Covered 558873012475635 132029 270393675 :=
  (join (join (join (join (join part77_0 part77_8) (join part77_16 part77_24)) (join (join part77_32 part77_40) (join part77_48 part77_56))) (join (join (join part77_64 part77_72) (join part77_80 part77_88)) (join (join part77_96 part77_104) (join part77_112 part77_120)))) tail77)

-- The last filter clears the sole surviving bit of this block.
example : block 56755133 2097152 (filters77.take 33) = 2^(57519301 - 56755133) := by
  decide +kernel

private theorem multiplierRange77 (i : Nat) :
    (2^66 + 67 < 558873012475635 * i ∧ 558873012475635 * i ≤ 2^77) ↔
      (132029 ≤ i ∧ i < 270393675) := by omega

theorem exclude77Band {n : Nat} (h : Clear n) (lo : 2^66 + 67 < n)
    (hi : n ≤ 2^77) : False := by
  obtain ⟨i, rfl⟩ := dvd558873012475635 h lo
  obtain ⟨first, stop⟩ := (multiplierRange77 i).mp ⟨lo, hi⟩
  exact cover77 i first stop h

#print axioms dvd67
#print axioms exclude77Band

end Sieve
