import CoverFiveProgression

namespace ModularCovers

private def powerResidue (a p : Nat) : Nat → Nat
  | 0 => 1%p
  | n+1 => (powerResidue a p n * a)%p

private theorem powerResidue_eq (a p n : Nat) : powerResidue a p n = a^n%p := by
  induction n with
  | zero => rfl
  | succ n ih => rw [powerResidue, ih, pow_succ, Nat.mod_mul_mod]

private def scanResidues (a p target : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | n+1, v => v == target || scanResidues a p target n ((v*a)%p)

private theorem scan_contains {a p j n i : Nat} (hi : i < n) :
    scanResidues a p (powerResidue a p (j+i)) n (powerResidue a p j) = true := by
  induction n generalizing i j with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [scanResidues]
    | succ i =>
      apply Bool.or_eq_true_iff.mpr
      right
      change scanResidues a p (powerResidue a p (j+(i+1))) n
        (powerResidue a p (j+1)) = true
      rw [show j+(i+1) = (j+1)+i by omega]
      exact ih (by omega)

def checkSevenResidues (a p j : Nat) : Bool :=
  scanResidues a p ((powerResidue a p j + 1)%p) (j-1) (powerResidue a p 1)

theorem checkSevenResidues_of_proper {b p j k : Nat} (hw : ProperWitness b p j k) :
    checkSevenResidues (b%p) p j = true := by
  have h := check_residue_of_properWitness hw
  obtain ⟨q,hq,l,hl,hlj,hm⟩ := check_iff.mp h
  simp only [List.mem_singleton] at hq
  subst q
  unfold checkSevenResidues
  have eq : (powerResidue (b%p) p j + 1)%p =
      powerResidue (b%p) p (1+(l-1)) := by
    rw [show 1+(l-1)=l by omega, powerResidue_eq, powerResidue_eq]
    rw [Nat.mod_add_mod]
    exact hm
  rw [eq]
  exact scan_contains (by omega)

#print axioms checkSevenResidues_of_proper

end ModularCovers
