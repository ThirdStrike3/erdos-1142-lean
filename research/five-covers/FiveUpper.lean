import FiveResidues

namespace ModularCovers.Five
open Four
set_option maxHeartbeats 2000000

/-- Branch on a pattern serving the first uncovered test. Reuse is allowed. -/
private def missesAll : Nat → List Nat → Bool
  | 0, js => !js.isEmpty
  | _+1, [] => false
  | n+1, j::js => patterns.all fun m =>
      !m.testBit j || missesAll n (js.filter fun i => !m.testBit i)

private theorem impossible {b : Nat} (n : Nat) (js ps : List Nat)
    (check : missesAll n js) (sub : ∀ j ∈ js, j ∈ tests)
    (size : ps.length ≤ n) (prime : ∀ p ∈ ps, Nat.Prime p)
    (avoid : ∀ p ∈ ps, p ∉ wanted)
    (hits : ∀ j ∈ js, ∃ p ∈ ps, Hit b p j) : False := by
  induction n generalizing js ps with
  | zero =>
    have e : ps = [] := List.length_eq_zero_iff.mp (by omega)
    cases js with
    | nil => simp [missesAll] at check
    | cons j js => simpa [e] using hits j (by simp)
  | succ n ih =>
    cases js with
    | nil => simp [missesAll] at check
    | cons j js =>
      obtain ⟨p,hp,a⟩ := hits j (by simp)
      obtain ⟨m,hm,rep⟩ := fits_of_prime (b := b) (prime p hp) (avoid p hp)
      have e := rep j (sub j (by simp)) a
      rw [missesAll] at check
      have nextCheck := List.all_eq_true.mp check m hm
      simp only [e, Bool.not_true, Bool.false_or] at nextCheck
      refine ih _ (ps.erase p) nextCheck ?_ ?_ (fun q h => prime q (List.mem_of_mem_erase h))
        (fun q h => avoid q (List.mem_of_mem_erase h)) ?_
      · intro i hi
        exact sub i (List.mem_cons_of_mem _ (List.mem_filter.mp hi).1)
      · have := List.length_erase_of_mem hp
        omega
      · intro i hi
        obtain ⟨mem,miss⟩ := List.mem_filter.mp hi
        have h := List.mem_cons_of_mem j mem
        obtain ⟨q,hq,hit⟩ := hits i h
        have ne : q ≠ p := by
          rintro rfl
          simp [rep i (sub i h) hit] at miss
        exact ⟨q,(List.mem_erase_of_ne ne).mpr hq,hit⟩

private theorem checked : missesAll 4 tests := by native_decide

/-- Stronger than the genuine-cover statement. Repetitions are harmless. -/
theorem five_meets {b : Nat} {ps : List Nat} (size : ps.length ≤ 5)
    (prime : ∀ p ∈ ps, Nat.Prime p) (cover : Covers b ps) :
    ∃ p ∈ ps, p ∈ wanted := by
  by_contra h
  have avoid : ∀ p ∈ ps, p ∉ wanted := fun p hp hw => h ⟨p,hp,hw⟩
  obtain ⟨q,hq,k,hk,lt,e,_,_⟩ := cover 2 (by decide)
  have hit : Hit b q 2 := ⟨k,hk,lt,e⟩
  have ne2 : q ≠ 2 := by
    rintro rfl
    have : k = 1 := by omega
    subst k
    have hm : b%2 ≡ b [MOD 2] := Nat.mod_modEq ..
    have eq := ((hm.pow 2).add_right 1).trans (Nat.ModEq.trans e (hm.pow 1).symm)
    have small := Nat.mod_lt b (by decide : 0 < 2)
    rcases (show b%2 = 0 ∨ b%2 = 1 by omega) with r|r <;> rw [r] at eq <;> revert eq <;> decide
  apply impossible (b := b) 4 tests (ps.erase q) checked (fun _ h => h)
    (by have := List.length_erase_of_mem hq; omega)
    (fun _ a => prime _ (List.mem_of_mem_erase a))
    (fun _ a => avoid _ (List.mem_of_mem_erase a))
  intro j hj
  have low : ∀ t ∈ tests, 2 ≤ t := by decide
  obtain ⟨p,hp,i,hi,hij,he,_⟩ := cover j (low j hj)
  have a : Hit b p j := ⟨i,hi,hij,he⟩
  have ne : p ≠ q := by
    rintro rfl
    have sm := reserved j hj (prime p hp) hit a
    have av := avoid p hp
    simp [wanted] at sm av
    omega
  exact ⟨p,(List.mem_erase_of_ne ne).mpr hp,a⟩

#print axioms five_meets
end ModularCovers.Five
