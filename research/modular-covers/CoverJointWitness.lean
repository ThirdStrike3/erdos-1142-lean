import CoverClassification
import CoverUnbounded
import CoverJoint6_18

namespace ModularCovers

/-- A witness in the exact sense of `Covers`, with its prime and exponent named. -/
def ProperWitness (b p j k : Nat) : Prop :=
  0 < k ∧ k < j ∧ (b^j + 1) % p = b^k % p ∧ 1 < p ∧ p < b^j + 1 - b^k

theorem dvd_difference_of_properWitness {b p j k : Nat}
    (h : ProperWitness b p j k) : (p : ℤ) ∣ difference (b : ℤ) j k := by
  have hm : b^k ≡ b^j + 1 [MOD p] := h.2.2.1.symm
  have hd := Nat.modEq_iff_dvd.mp hm
  simpa [difference, sub_add_eq_add_sub] using hd

theorem candidate_of_two_properWitnesses {b p k l : Nat} (hp : Nat.Prime p)
    (h3 : p ≠ 3) (h5 : p ≠ 5)
    (hf : ProperWitness b p 6 k) (hg : ProperWitness b p 18 l) :
    p ∈ jointCandidates6_18 := by
  have h2 : p ≠ 2 := by
    rintro rfl
    exact not_mod_two (by decide : 0 < 6) hf.1 hf.2.2.1
  exact mem_jointCandidates6_18_of_shared_witnesses b hp h2 h3 h5
    hf.1 hf.2.1 hg.1 hg.2.1 (dvd_difference_of_properWitness hf)
    (dvd_difference_of_properWitness hg)

/-- If the first two primes miss both exponents, the cover forces the third
prime to supply both witnesses. -/
theorem candidate_of_cover_with_two_misses {b q p : Nat}
    (cover : Covers b [5, q, p]) (hp : Nat.Prime p) (h3 : p ≠ 3) (h5 : p ≠ 5)
    (miss6 : ∀ k, ¬ProperWitness b 5 6 k ∧ ¬ProperWitness b q 6 k)
    (miss18 : ∀ k, ¬ProperWitness b 5 18 k ∧ ¬ProperWitness b q 18 k) :
    p ∈ jointCandidates6_18 := by
  have witness {j : Nat} (hj : 2 ≤ j)
      (miss : ∀ k, ¬ProperWitness b 5 j k ∧ ¬ProperWitness b q j k) :
      ∃ k, ProperWitness b p j k := by
    obtain ⟨r, hr, k, hk⟩ := cover j hj
    change ProperWitness b r j k at hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ((miss k).1 hk).elim
    · exact ((miss k).2 hk).elim
    · exact ⟨k, hk⟩
  obtain ⟨k, hk⟩ := witness (by decide : 2 ≤ 6) miss6
  obtain ⟨l, hl⟩ := witness (by decide : 2 ≤ 18) miss18
  exact candidate_of_two_properWitnesses hp h3 h5 hk hl

private theorem five_misses {b j k : Nat} (hj : j = 6 ∨ j = 18) :
    ¬ ProperWitness b 5 j k := by
  intro hw
  have hm : b % 5 ≡ b [MOD 5] := Nat.mod_modEq ..
  have he : ((b % 5)^j + 1) % 5 = (b % 5)^k % 5 :=
    ((hm.pow j).add_right 1).trans (hw.2.2.1.trans (hm.pow k).symm)
  have table : ∀ (a : Fin 5) (i : Fin 18), 0 < i.val →
      (a.val^6 + 1) % 5 ≠ a.val^i.val % 5 ∧
      (a.val^18 + 1) % 5 ≠ a.val^i.val % 5 := by decide +kernel
  have h := table ⟨b % 5, Nat.mod_lt _ (by decide)⟩
    ⟨k, by have := hw.2.1; omega⟩ hw.1
  rcases hj with rfl | rfl
  · exact h.1 he
  · exact h.2 he

private theorem root_misses {b q j k : Nat} (hq : Nat.Prime q) (h7 : 7 < q)
    (root : b^2 + 1 ≡ b [MOD q]) (hj : j = 6 ∨ j = 18) :
    ¬ ProperWitness b q j k := by
  intro hw
  have h6 := (qCycle root).1
  have hj1 : b^j ≡ 1 [MOD q] := by
    rcases hj with rfl | rfl
    · exact h6
    · rw [show (18 : Nat) = 6 * 3 by decide, pow_mul]
      simpa using h6.pow 3
  have hk2 : b^k ≡ 2 [MOD q] :=
    hw.2.2.1.symm.trans (by simpa using hj1.add_right 1)
  have hk6 : (b^k)^6 ≡ 1 [MOD q] := by
    rw [← pow_mul, Nat.mul_comm k 6, pow_mul]
    simpa using h6.pow k
  have h64 : 1 ≡ 64 [MOD q] := hk6.symm.trans (by simpa using hk2.pow 6)
  have hd : q ∣ 63 := (Nat.modEq_iff_dvd' (by decide : 1 ≤ 64)).mp h64
  rcases hq.dvd_mul.mp (show q ∣ 3^2 * 7 from hd) with h3 | h7'
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 3)).mp
      (hq.dvd_of_dvd_pow h3)
    omega
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 7)).mp h7'
    omega

/-- The 24-prime reduction for the branch with 5 and a prime greater than 7
serving exponent 2. -/
theorem candidate_of_cover_with_five {b q p : Nat}
    (cover : Covers b [5, q, p]) (hp : Nat.Prime p) (h3 : p ≠ 3) (h5 : p ≠ 5)
    (hq : Nat.Prime q) (h7 : 7 < q) (atTwo : ProperWitness b q 2 1) :
    p ∈ jointCandidates6_18 := by
  have root : b^2 + 1 ≡ b [MOD q] := by simpa using atTwo.2.2.1
  exact candidate_of_cover_with_two_misses cover hp h3 h5
    (fun _ => ⟨five_misses (Or.inl rfl), root_misses hq h7 root (Or.inl rfl)⟩)
    (fun _ => ⟨five_misses (Or.inr rfl), root_misses hq h7 root (Or.inr rfl)⟩)

example : ProperWitness 9 7 6 1 ∧ ProperWitness 9 7 18 1 := by unfold ProperWitness; decide
example : ¬ProperWitness 3 7 2 1 := by unfold ProperWitness; decide

theorem jointCandidates6_18_nodup : jointCandidates6_18.Nodup := by decide

#print axioms jointCandidates6_18_nodup
#print axioms candidate_of_cover_with_five
#print axioms candidate_of_two_properWitnesses
#print axioms candidate_of_cover_with_two_misses

end ModularCovers
