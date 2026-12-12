import PowerCover

namespace Listed
open PowerCover PowerRelations Sieve

def Band (b lo stop : Nat) (xs : List Nat) : Prop :=
  ∀ n, lo ≤ n → n < stop → Strict b n → n ∈ xs

theorem join {b lo mid hi : Nat} {xs : List Nat}
    (l : Band b lo mid xs) (r : Band b mid hi xs) : Band b lo hi xs := by
  intro n hn ht h
  by_cases e : n < mid
  · exact l n hn e h
  · exact r n (by omega) ht h

private theorem weak {b n : Nat} (h : Strict b n) : Relaxed b n :=
  ⟨h.1, fun k hk ht => Or.inl (h.2 k hk ht)⟩

/-- Each 53-bit record gives a 24-bit index, 5-bit exponent and 24-bit divisor.
Zero denotes list membership and one denotes a unit difference. -/
def validMark (b d a : Nat) (xs : List Nat) (j k p : Nat) : Bool :=
  if p = 0 then xs.contains (a+d*j)
  else if p = 1 then decide (0 < k ∧ a+d*j = b^k+1)
  else hitOK b d ⟨a,j,p,k⟩

def bitmap (b d a : Nat) (xs : List Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | f+1, c =>
    if c = 0 then 0 else
    let j := c % 16777216
    if validMark b d a xs j ((c >>> 24) % 32) ((c >>> 29) % 16777216)
    then 2^j ||| bitmap b d a xs f (c >>> 53) else 0

private theorem marked {b d a j f c : Nat} {xs : List Nat}
    (h : Strict b (a+d*j)) (bit : (bitmap b d a xs f c).testBit j) : a+d*j ∈ xs := by
  induction f generalizing c with
  | zero => simp [bitmap] at bit
  | succ f ih =>
    rw [bitmap] at bit
    split at bit
    · simp at bit
    dsimp only at bit
    split at bit
    · rename_i ok
      rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at bit
      rcases bit with eq | tail
      · subst j
        unfold validMark at ok
        split at ok
        · simpa using ok
        split at ok
        · obtain ⟨hk,e⟩ := of_decide_eq_true ok
          exact absurd (by omega) (h.2 _ hk (by omega)).ne_one
        · obtain ⟨hp,hk,ht,he⟩ := of_decide_eq_true ok
          exact (avoid (weak h) hp hk ht he).elim
      · exact ih tail
    · simp at bit

def checkLeaf (b stop : Nat) (ts : List Tile) (xs : List Nat) (fuel : Nat)
    (codes : Nat → Nat) (a d : Nat) : Bool :=
  let x := filterBits a ts (2^((stop-1-a)/d+1)-1)
  x == 0 || x == bitmap b d a xs fuel (codes a)

theorem certify {b K lo stop width : Nat} {rs : List ProgressionRow}
    {ss : List Split} {ts : List Tile} {xs : List Nat} {fuel : Nat} {codes : Nat → Nat}
    (hb : 0 < b) (ok : rs.all (valid b K lo 1)) (spl : splitChecks rs 1 ss)
    (tiles : ts.all (tileOK b K lo (finalStride 1 ss) width))
    (pos : 0 < finalStride 1 ss)
    (span : stop ≤ lo + finalStride 1 ss * width)
    (done : cover (checkLeaf b stop ts xs fuel codes) stop ss lo 1) : Band b lo stop xs := by
  intro n lower upper h
  by_contra absent
  have eq : lo + 1*(n-lo) = n := by omega
  apply cover_sound_of (fun n => Strict b n ∧ n ∉ xs) (first:=lo) ss ?_ (Nat.le_refl _) spl done (by rwa [eq]) (by rw [eq]; exact ⟨h, absent⟩)
  · intro r mem
    rw [eq]
    exact pass hb (weak h) lower (List.all_eq_true.mp ok r mem) (by rw [Nat.one_mul])
  · intro a j ha lt candidate checked _
    have hj : j < width := by
      by_contra! hn
      have := Nat.mul_le_mul_left (finalStride 1 ss) hn
      omega
    have bound := (Nat.le_div_iff_mul_le pos).2
      (show j * finalStride 1 ss ≤ stop-1-a by rw [Nat.mul_comm]; omega)
    have bit := survives hb tiles ha hj (weak candidate.1)
      (x:=2^((stop-1-a)/finalStride 1 ss+1)-1) (by simp [show j < (stop-1-a)/finalStride 1 ss+1 by omega])
    simp only [checkLeaf, Bool.or_eq_true, beq_iff_eq] at checked
    rcases checked with zero | residual
    · simp [zero] at bit
    · rw [residual] at bit
      exact candidate.2 (marked candidate.1 bit)

private def fac : Nat → Nat
  | 0 => 1
  | m+1 => (m+1)*fac m

private theorem divides {p m : Nat} (hp : 0 < p) (hm : p ≤ m) : p ∣ fac m := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [fac]
    by_cases e : p = m+1
    · rw [e]; exact Nat.dvd_mul_right _ _
    · exact dvd_mul_of_dvd_right (ih (by omega)) _

private def primeTest (n : Nat) : Bool :=
  decide (2 ≤ n ∧ n < 2801^2 ∧ Nat.gcd n (fac (min (n-1) 2800)) = 1)

private theorem primeSound {n : Nat} (ok : primeTest n) : n.Prime := by
  obtain ⟨low,high,g⟩ := of_decide_eq_true ok
  by_contra np
  have sq := Nat.minFac_sq_le_self (by omega : 0 < n) np
  have m := (Nat.minFac_prime (by omega : n ≠ 1)).two_le
  have bound : n.minFac ≤ 2800 := by
    by_contra! big
    exact (Nat.not_lt_of_ge ((Nat.pow_le_pow_left big 2).trans sq)) high
  have := Nat.mul_le_mul_left n.minFac m
  rw [Nat.pow_two] at sq
  have dvd := Nat.dvd_gcd (Nat.minFac_dvd n)
    (divides (by omega) (show n.minFac ≤ min (n-1) 2800 by omega))
  rw [g] at dvd
  have := Nat.eq_one_of_dvd_one dvd
  omega

def accepts (b n : Nat) : Bool :=
  decide (b < n ∧ n ≤ b^12) && (List.range 12).all fun k =>
    if 0 < k ∧ b^k < n then primeTest (n-b^k) else true

theorem classify {b stop : Nat} {xs : List Nat} (hb : 0 < b)
    (band : Band b (b+1) (stop+1) xs) (ok : xs.all (accepts b))
    {n : Nat} (hn : n ≤ stop) : Strict b n ↔ n ∈ xs := by
  constructor
  · exact fun h => band n h.1 (by omega) h
  intro mem
  have test := List.all_eq_true.mp ok n mem
  simp only [accepts, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at test
  refine ⟨test.1.1, ?_⟩
  intro k hk ht
  have lt : k < 12 := by
    by_contra! ge
    exact (Nat.not_lt_of_ge (test.1.2.trans (Nat.pow_le_pow_right hb ge))) ht
  have e := test.2 k lt
  rw [if_pos ⟨hk,ht⟩] at e
  exact primeSound e

#print axioms classify
#print axioms certify
end Listed
