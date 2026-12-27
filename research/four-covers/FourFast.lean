import FourMenuData

namespace ModularCovers.Four

private def occurs (p a r : Nat) : Nat → Bool
  | 0 => false
  | k+1 => (a^(k+1)%p == r) || occurs p a r k

private theorem occurs_of (p a r n k : Nat) (hk : 0 < k) (hle : k ≤ n)
    (e : a^k%p = r) : occurs p a r n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [occurs, Bool.or_eq_true]
    by_cases h : k = n+1
    · exact .inl (beq_iff_eq.mpr (h ▸ e))
    · exact .inr (ih (by omega))

def quick (p a : Nat) : Bool :=
  let m := bits (J.filter fun j => occurs p a ((a^j+1)%p) (j-1)) ||| bits (K.drop 8)
  (menu.take 8).any (fun r => r.1 == 0 && (m ||| r.2 == r.2)) || test menu K p a

theorem of_quick {p b : Nat} (h : quick p (b%p)) :
    ∃ r ∈ menu, represents b p K r := by
  simp only [quick, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨r,hr,hr0,he⟩ | h
  · refine ⟨r,List.mem_of_mem_take hr,.inl hr0,fun j hj hit => ?_⟩
    have hh : j ∈ J ∨ j ∈ K.drop 8 := by
      have hK : K = J ++ K.drop 8 := by decide
      exact List.mem_append.mp (hK ▸ hj : j ∈ J ++ K.drop 8)
    have eq := congrArg (fun m : Nat => m.testBit j) he
    simp only [Nat.testBit_or] at eq
    rcases hh with hJ|hR
    · obtain ⟨k,hk,hkj,hb⟩ := hit
      have hm : b%p ≡ b [MOD p] := Nat.mod_modEq ..
      have ho := occurs_of p (b%p) (((b%p)^j+1)%p) (j-1) k hk (by omega)
        (((hm.pow j).add_right 1).trans (hb.trans (hm.pow k).symm)).symm
      have hb' := (bits_spec (J.filter fun i => occurs p (b%p) (((b%p)^i+1)%p) (i-1)) j).mpr
        (List.mem_filter.mpr ⟨hJ, ho⟩)
      simpa [hb'] using eq.symm
    · simpa [(bits_spec _ j).mpr hR] using eq.symm
  · exact represents_of_test h

def block (p i : Nat) : Bool :=
  (List.range' (i*256) (min 256 (p-i*256))).all (quick p)

def checked (p : Nat) : Bool := (List.range ((p+255)/256)).all (block p)

end ModularCovers.Four
