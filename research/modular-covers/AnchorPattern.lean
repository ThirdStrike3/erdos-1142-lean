import FourBezout
import CoverUnbounded

namespace ModularCovers.AnchorPattern
open Four

-- Small integer Bezout certificates for the exceptional index 4 and
-- the four phases outside the two guaranteed progressions.
private def table : Nat → List (List Cert)
  | 4 => [[([4,1,-1,-2],[-1,2]),
      ([-2,-1,1,1],[0,-1]),
      ([2,1,-1,-1],[1,1])]]
  | 7 => [[([0,1,1,0,-1,-1],[1]),
      ([1,1,1,0,-1,-1],[1]),
      ([4,5,1,-1,-3,-2,1],[3,-1]),
      ([4,6,2,-4,-3,-1,2],[3,-2]),
      ([1,2,1,-1,-2,0,1],[1,-1]),
      ([0,1,1,0,-1,-1,1],[1,-1])]]
  | 9 => [[([2,0,-1,-1,0,1,1,0,-1],[-1,1]),
      ([-1,0,1,0,-1,-1,0,1,1],[0,-1]),
      ([0,0,0,1,1,0,-1,-1],[1]),
      ([0,1,1,0,0,-1,-1,0,1],[1,-1]),
      ([1,2,1,-1,-2,-1,0,1,1],[0,-1]),
      ([-2,-2,0,2,2,0,-1,-1],[1]),
      ([2,1,-1,-2,-1,1,2,0,-1],[-1,1]),
      ([-1,0,1,1,0,-1,-1,0,1],[0,-1])]]
  | 11 => [[([-2,-1,0,1,1,0,-1,-1,0,1,1],[0,-1]),
      ([6,4,-1,-3,-2,1,3,2,-1,-3,-2],[1,2]),
      ([5,4,-1,-3,-1,2,3,1,-2,-3,-1],[2,1]),
      ([1,1,0,-1,0,1,1,0,-1,-1],[1]),
      ([0,0,0,0,0,1,1,0,-1,-1],[1]),
      ([-1,0,1,1,0,-1,-1,-1,0,1,1],[0,-1]),
      ([-2,-1,1,2,1,-1,-2,-1,0,1,1],[0,-1]),
      ([6,4,-2,-6,-4,2,6,4,-1,-3,-2],[1,2]),
      ([5,4,-1,-5,-4,1,5,4,-1,-3,-1],[2,1]),
      ([1,1,0,-1,-1,0,1,1,0,-1],[1])]]
  | 12 => [[([2,2,1,-1,-2,-1,1,2,1,-1,-2,-1],[1,1]),
      ([5,4,1,-2,-3,-1,2,3,1,-2,-3,-1],[2,1]),
      ([2,2,0,-1,-1,0,1,1,0,-1,-1],[1]),
      ([4,5,1,-4,-2,1,3,2,-1,-3,-2,1],[3,-1]),
      ([1,2,1,-1,-2,1,2,1,-1,-2,-1,1],[2,-1]),
      ([0,0,0,0,0,0,1,1,0,-1,-1],[1]),
      ([2,1,-1,-2,-1,1,2,2,1,-1,-2,-1],[1,1]),
      ([5,4,-1,-5,-4,1,5,4,1,-2,-3,-1],[2,1]),
      ([2,2,0,-2,-2,0,2,2,0,-1,-1],[1]),
      ([4,5,1,-4,-5,-1,4,5,1,-4,-2,1],[3,-1]),
      ([1,2,1,-1,-2,-1,1,2,1,-1,-2,1],[2,-1])]]
  | _ => []

private theorem forbidden : ∀ h ∈ [4,7,9,11,12], Joint [2,3,7] 2 h := by
  have ok : ∀ h ∈ [4,7,9,11,12], tableOK [2,3,7] 2 h (table h) = true := by decide +kernel
  intro h hh
  exact joint_of_table (table h) (by decide) (ok h hh)

private theorem cycle {b p : Nat} (h : b^6 ≡ 1 [MOD p]) {j r : Nat}
    (eq : j%6 = r%6) : b^j ≡ b^r [MOD p] := by
  have red (u : Nat) : b^u ≡ b^(u%6) [MOD p] := by
    have a := (h.pow (u/6)).mul_left (b^(u%6))
    rwa [one_pow,mul_one,← pow_mul,← pow_add,Nat.mod_add_div] at a
  exact (red j).trans (by rw [eq]; exact (red r).symm)

def Pattern (j : Nat) : Prop := j%6 = 2 ∨ (j%6 = 4 ∧ 10 ≤ j)

theorem guaranteed {b p j : Nat} (root : b^2+1 ≡ b [MOD p]) (a : Pattern j) :
    Hit b p j := by
  obtain ⟨six,four⟩ := qCycle root
  rcases a with h|⟨h,l⟩
  · refine ⟨1,by decide,by omega,?_⟩
    simpa using ((cycle six (j := j) (r := 2) h).add_right 1).trans root
  · exact ⟨5,by decide,by omega,((cycle six (j := j) (r := 4) h).add_right 1).trans four⟩

theorem exact_pattern {b p j : Nat} (hp : Nat.Prime p) (big : 7 < p)
    (root : b^2+1 ≡ b [MOD p]) : Hit b p j ↔ Pattern j := by
  refine ⟨?_,guaranteed root⟩
  intro hit
  have two : Hit b p 2 := ⟨1,by decide,by decide,by simpa using root⟩
  have avoid (i : Nat) (hi : i ∈ [4,7,9,11,12]) (w : Hit b p i) : False := by
    have := forbidden i hi hp two w
    simp at this
    omega
  by_contra no
  unfold Pattern at no
  by_cases h : j = 4
  · exact avoid 4 (by decide) (h ▸ hit)
  obtain ⟨k,hk,l,e⟩ := hit
  let r := 7+(j-1)%6
  let t := 1+(k-1)%6
  have ri : r ∈ [4,7,9,11,12] := by simp [r]; omega
  have six := (qCycle root).1
  have a : b^r ≡ b^j [MOD p] := cycle six (by unfold r; omega)
  have c : b^k ≡ b^t [MOD p] := cycle six (by unfold t; omega)
  exact avoid r ri ⟨t,by unfold t; omega,by unfold t r; omega,
    (a.add_right 1).trans (Nat.ModEq.trans e c)⟩

#print axioms exact_pattern
end ModularCovers.AnchorPattern
