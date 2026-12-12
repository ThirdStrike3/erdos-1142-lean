import Certificate
namespace Sieve

/-- Residues of inv * 2^k for positive exponents through K. -/
def forbidden (p inv : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => forbidden p inv k ||| 2^((inv * 2^(k+1)) % p)

def maskOK (m p K mask inv : Nat) : Bool :=
  decide (1 < p ∧ m * inv % p = 1 ∧ (mask ||| forbidden p inv K) = 2^p - 1)

theorem maskPass {m i p K mask inv : Nat}
    (h : Clear (m*i)) (ht : 2^K + p < m*i) (hc : maskOK m p K mask inv) :
    mask.testBit (i % p) := by
  obtain ⟨hp, hi, eq⟩ := of_decide_eq_true hc
  have allBits : (mask ||| forbidden p inv K).testBit (i % p) := by
    rw [eq]
    simp [Nat.mod_lt i (show 0 < p by omega)]
  rw [Nat.testBit_or, Bool.or_eq_true] at allBits
  rcases allBits with kept | bad
  · exact kept
  exfalso
  clear eq hc
  induction K with
  | zero => simp [forbidden] at bad
  | succ k ih =>
    rw [forbidden, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow,
        decide_eq_true_eq] at bad
    rcases bad with prev | e
    · exact ih (Nat.lt_of_le_of_lt (Nat.add_le_add_right
        (Nat.pow_le_pow_right (by decide) (Nat.le_succ k)) _) ht) prev
    apply h p (k+1) hp (by omega) ht
    calc
      m*i % p = m*(i%p) % p := (Nat.mul_mod_mod ..).symm
      _ = m*(inv*2^(k+1)) % p := by rw [← e, Nat.mul_mod_mod]
      _ = 2^(k+1) % p := by rw [← Nat.mul_assoc, ← Nat.mod_mul_mod, hi, Nat.one_mul]

/-- One periodic filter, with a modular inverse and a tiling depth. -/
structure Row where
  p : Nat
  z : Nat
  inv : Nat
  depth : Nat

def valid (m k first width : Nat) (r : Row) : Bool :=
  decide (1 < r.p ∧ 2^k + r.p < m * first ∧ width + r.p ≤ r.p * 2^r.depth) &&
    maskOK m r.p k r.z r.inv

/-- Bit j refers to multiplier a+j. Only the phase of a is needed. -/
def block (a len : Nat) : List Row → Nat
  | [] => 2^len - 1
  | r :: rs => (tile r.p r.z r.depth >>> (a % r.p)) &&& block a len rs

theorem survives {m k first width a len j : Nat} {rs : List Row}
    (ok : rs.all (valid m k first width)) (ha : first ≤ a)
    (hl : len ≤ width) (hj : j < len) (h : Clear (m * (a+j))) :
    (block a len rs).testBit j := by
  induction rs with
  | nil => simp [block, hj]
  | cons r rs ih =>
    rw [List.all_cons, Bool.and_eq_true] at ok
    obtain ⟨hv, tail⟩ := ok
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at hv
    obtain ⟨⟨hp, ht, span⟩, hc⟩ := hv
    rw [block, Nat.testBit_and, Bool.and_eq_true, Nat.testBit_shiftRight]
    refine ⟨bit_tile ?_ ?_, ih tail⟩
    · have := Nat.mod_lt a (show 0 < r.p by omega)
      omega
    · rw [Nat.mod_add_mod]
      exact maskPass h (Nat.lt_of_lt_of_le ht (Nat.mul_le_mul_left m (by omega))) hc

def Covered (m a b : Nat) : Prop :=
  ∀ i, a ≤ i → i < b → Clear (m*i) → False

theorem segment {m k first width : Nat} {rs : List Row}
    (ok : rs.all (valid m k first width)) (a b : Nat)
    (ha : first ≤ a) (hl : b-a ≤ width) (zero : block a (b-a) rs = 0) :
    Covered m a b := by
  intro i lo hi h
  have h' : Clear (m * (a + (i-a))) := by rwa [Nat.add_sub_of_le lo]
  exact dead (survives ok ha hl (show i-a < b-a by omega) h') zero

/-- A block may use a shorter prefix of the validated common row table. -/
theorem segmentPrefix {m k first width : Nat} {rs : List Row}
    (ok : rs.all (valid m k first width)) (count a b : Nat)
    (ha : first ≤ a) (hl : b-a ≤ width) (zero : block a (b-a) (rs.take count) = 0) :
    Covered m a b := by
  have prefixOK : (rs.take count).all (valid m k first width) :=
    List.all_eq_true.mpr fun r hr => List.all_eq_true.mp ok r (List.mem_of_mem_take hr)
  exact segment prefixOK a b ha hl zero

theorem join {m a b c : Nat} (left : Covered m a b) (right : Covered m b c) :
    Covered m a c := by
  intro i lo hi h
  by_cases e : i < b
  · exact left i lo e h
  · exact right i (by omega) hi h

/-- Each full block retains its own prefix length. -/
def batch (rs : List Row) (w a : Nat) : List Nat → Bool
  | [] => true
  | n :: ns => decide (block a w (rs.take n) = 0) && batch rs w (a+w) ns

theorem batchCover {m k first w : Nat} {rs : List Row}
    (ok : rs.all (valid m k first w)) (a : Nat) (ns : List Nat)
    (ha : first ≤ a) (hz : batch rs w a ns) : Covered m a (a+ns.length*w) := by
  induction ns generalizing a with
  | nil =>
    intro i lo hi
    simp at hi
    omega
  | cons n ns ih =>
    rw [batch, Bool.and_eq_true, decide_eq_true_eq] at hz
    rw [List.length_cons, Nat.succ_mul, show a + (ns.length*w+w) = a+w+ns.length*w by omega]
    exact join (segmentPrefix ok n a (a+w) ha (by omega) (by simpa using hz.1))
      (ih (a+w) (by omega) hz.2)

end Sieve
