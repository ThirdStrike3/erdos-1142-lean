import ModularCovers

namespace ModularCovers.Sharp

def ps : List Nat := [7,23,251]
def b : Nat := 27730

def Serves (j : Nat) : Prop :=
  ∃ p ∈ ps, ∃ k, 0 < k ∧ k < j ∧
    (b^j + 1) % p = b^k % p ∧ 1 < p ∧ p < b^j + 1 - b^k

private theorem extend {p r t k : Nat} (mem : p ∈ ps) (pos : 0 < k)
    (lt : k < r) (hit : (b^r+1)%p = b^k%p) (cycle : b^t%p = 1%p)
    (n : Nat) : Serves (r+t*n) := by
  have cyc : b^t ≡ 1 [MOD p] := cycle
  have e := (cyc.pow n).mul_left (b^r)
  rw [one_pow, mul_one, ← pow_mul, ← pow_add] at e
  have hp : 1 < p ∧ p < b := (by decide : ∀ p ∈ ps, 1 < p ∧ p < b) p mem
  refine ⟨p,mem,k,pos,by omega,(e.add_right 1).trans (show b^r+1 ≡ b^k [MOD p] from hit),hp.1,?_⟩
  have hb : 3 ≤ b := by decide
  have a : b ≤ b^k := by
    simpa using Nat.pow_le_pow_right (by omega : 0 < b) (show 1 ≤ k from pos)
  have c : b^(k+1) ≤ b^(r+t*n) := Nat.pow_le_pow_right (by omega) (by omega)
  rw [pow_succ] at c
  have := Nat.mul_le_mul_left (b^k) hb
  omega

private def good (p r t k : Nat) : Prop :=
  0 < k ∧ k < r ∧ (b^r+1)%p = b^k%p ∧ b^t%p = 1%p

private theorem row {p r t k : Nat} (mem : p ∈ ps) (h : good p r t k) (n : Nat) :
    Serves (r+t*n) := extend mem h.1 h.2.1 h.2.2.1 h.2.2.2 n

private def ks : List Nat :=
  [31,47,19,60,81,100,209,90,189,219,230,162,102,76,80,223,194,196,239,134,
   71,131,166,117,9,46,221,171,193,180,48,137,213,156,159,22,78,238,110,11,
   138,225,72,10,244,64,214,246,16,8,59,191,120,86,126,119,210,127,136,203,91,133]

private theorem last (n : Nat) (h : n < 62) : Serves (33+66*n) := by
  have ok : ∀ i ∈ List.range 62, good 251 (33+66*i) 0 (ks[i]?.getD 0) := by
    unfold good
    decide +kernel
  simpa using row (by decide : 251 ∈ ps) (ok n (List.mem_range.mpr h)) 0

private theorem middle (n : Nat) (h : 3+6*n < 4125) : Serves (3+6*n) := by
  let ws : List Nat := [2,1,11,15,12,0,7,16,18,14,21]
  have ok : ∀ i ∈ List.range 11, i ≠ 5 → good 23 (3+6*i) 66 (ws[i]?.getD 0) := by
    unfold good
    dsimp [ws]
    decide +kernel
  have eq : 3+6*n = 3+6*(n%11)+66*(n/11) := by omega
  by_cases e : n%11 = 5
  · rw [eq,e]
    exact last (n/11) (by omega)
  rw [eq]
  exact row (by decide : 23 ∈ ps) (ok _ (List.mem_range.mpr (Nat.mod_lt n (by decide))) e) _

theorem coveredBelow (j : Nat) (lo : 2 ≤ j) (hi : j < 4125) : Serves j := by
  by_cases e : j = 2
  · subst j
    exact row (by decide : 7 ∈ ps) (by unfold good; decide : good 7 2 0 1) 0
  by_cases f : j = 4
  · subst j
    exact row (by decide : 251 ∈ ps) (by unfold good; decide : good 251 4 0 3) 0
  by_cases g : j%6 = 3
  · have eq : j = 3+6*(j/6) := by omega
    exact eq.symm ▸ middle (j/6) (by omega)
  let ws : List Nat := [3,2,4,1,0,5]
  have ok : ∀ i ∈ List.range 6, i ≠ 4 → good 7 (5+i) 6 (ws[i]?.getD 0) := by
    unfold good
    dsimp [ws]
    decide +kernel
  let i := (j-5)%6
  have eq : j = 5+i+6*((j-5)/6) := by unfold i; omega
  have a : i < 6 ∧ i ≠ 4 := by unfold i; omega
  conv => arg 1; rw [eq]
  exact row (by decide : 7 ∈ ps) (ok i (List.mem_range.mpr a.1) a.2) _

theorem failure : ¬ ∃ p ∈ ps, ∃ k : Nat, (b^4125+1)%p = b^k%p := by
  rintro ⟨p,hp,k,e⟩
  have h : ∀ q ∈ ps, Nat.Prime q ∧ ¬ q ∣ b ∧ (b^4125+1)%q = 0 := by decide +kernel
  obtain ⟨pr,nd,z⟩ := h p hp
  exact nd (pr.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero (e.symm.trans z)))

#print axioms coveredBelow
#print axioms failure
end ModularCovers.Sharp
