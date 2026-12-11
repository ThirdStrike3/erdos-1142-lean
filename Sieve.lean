import Std
namespace Sieve

def Clear (n : Nat) : Prop :=
  ∀ p k : Nat, 1 < p → 0 < k → 2^k + p < n → n % p ≠ 2^k % p

def tile (p z : Nat) : Nat → Nat
  | 0 => z
  | d+1 => let t := tile p z d; t ||| (t <<< (p * 2^d))

theorem bit_tile {p z i d : Nat} (hi : i < p * 2^d)
    (hz : z.testBit (i % p)) : (tile p z d).testBit i := by
  induction d generalizing i with
  | zero =>
    simp only [Nat.pow_zero, Nat.mul_one] at hi
    rwa [Nat.mod_eq_of_lt hi] at hz
  | succ d ih =>
    rw [Nat.pow_succ, ← Nat.mul_assoc] at hi
    rw [tile, Nat.testBit_or, Bool.or_eq_true]
    by_cases h : i < p * 2^d
    · exact Or.inl (ih h hz)
    right
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true]
    refine ⟨decide_eq_true (by omega), ih (by omega) ?_⟩
    have e : (i - p * 2^d) % p = i % p := by
      conv => rhs; rw [← Nat.sub_add_cancel (Nat.le_of_not_lt h), Nat.add_mul_mod_self_left]
    rwa [e]

-- Six bits per residue encode an exponent for every cleared bit.
def check (m p K z code : Nat) : Bool :=
  (List.range p).all fun r =>
    let k := (code >>> (6*r)) % 64
    z.testBit r || decide (0 < k ∧ k ≤ K ∧ m*r % p = 2^k % p)

theorem passes {m i p K z code : Nat} (h : Clear (m*i)) (hp : 1 < p)
    (ht : 2^K + p < m*i) (hc : check m p K z code) :
    z.testBit (i % p) := by
  have e := List.all_eq_true.mp hc (i % p) (List.mem_range.mpr (Nat.mod_lt _ (by omega)))
  simp only [Bool.or_eq_true, decide_eq_true_eq] at e
  rcases e with a | ⟨hk, hK, he⟩
  · exact a
  · exfalso
    apply h p _ hp hk (Nat.lt_of_le_of_lt (Nat.add_le_add_right
      (Nat.pow_le_pow_right (by decide) hK) _) ht)
    rwa [Nat.mul_mod_mod] at he

theorem force {n p K code : Nat} (h : Clear n) (hp : 1 < p)
    (ht : 2^K + p < n) (hc : check 1 p K 1 code) : p ∣ n := by
  have e := passes (m:=1) (i:=n) (by simpa using h) hp (by simpa using ht) hc
  rw [show (1:Nat) = 2^0 by rfl, Nat.testBit_two_pow, decide_eq_true_eq] at e
  exact Nat.dvd_of_mod_eq_zero e.symm

theorem inside {a b i : Nat} (lo : a ≤ i) (hi : i < b) :
    ((2^b-1 : Nat) ^^^ (2^a-1)).testBit i := by
  simp [Nat.testBit_xor, hi, Nat.not_lt.mpr lo]

example : (tile 7 5 16 &&& tile 7 2 16) = 0 := by decide +kernel
end Sieve
