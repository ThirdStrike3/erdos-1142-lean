import Progression
import PowerRelations

namespace PowerCover
open PowerRelations Sieve

/-- The band [lo,hi) is empty even under the relaxed convention. -/
def EmptyBand (b lo hi : Nat) : Prop :=
  ∀ n, lo ≤ n → n < hi → Relaxed b n → False

theorem join {b lo mid hi : Nat} (l : EmptyBand b lo mid) (r : EmptyBand b mid hi) :
    EmptyBand b lo hi := by
  intro n hn ht h
  by_cases e : n < mid
  · exact l n hn e h
  · exact r n (by omega) ht h

theorem avoid {b n : Nat} (h : Relaxed b n) {p k : Nat}
    (hp : 1 < p) (hk : 0 < k) (ht : b^k + p < n) (e : n % p = b^k % p) : False := by
  have d := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq e)
  rcases h.2 k hk (by omega) with prime | one
  · exact Nat.not_prime_of_dvd_of_lt d hp (by omega) prime
  · omega

/-- In step coordinates, a power b^k strikes the residue inv * b^k. -/
def strikes (b p inv : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => strikes b p inv k ||| 2^((inv * b^(k+1)) % p)

def valid (b K lo d : Nat) (r : ProgressionRow) : Bool :=
  decide (1 < r.p ∧ b^K + r.p < lo ∧ d*r.inv % r.p = 1 ∧
    (r.mask ||| strikes b r.p r.inv K) = 2^r.p-1)

private theorem pass {b K lo d n i : Nat} {r : ProgressionRow}
    (hb : 0 < b) (h : Relaxed b n) (lower : lo ≤ n)
    (ok : valid b K lo d r) (eq : d*i ≡ n [MOD r.p]) : r.mask.testBit (i % r.p) := by
  obtain ⟨hp,ht,inv,allBits⟩ := of_decide_eq_true ok
  have e : (r.mask ||| strikes b r.p r.inv K).testBit (i % r.p) := by
    rw [allBits]
    simp [Nat.mod_lt i (show 0 < r.p by omega)]
  rw [Nat.testBit_or, Bool.or_eq_true] at e
  rcases e with kept | bad
  · exact kept
  exfalso
  clear ok allBits
  induction K with
  | zero => simp [strikes] at bad
  | succ k ih =>
    rw [strikes, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow,
      decide_eq_true_eq] at bad
    rcases bad with prev | e
    · exact ih (Nat.lt_of_le_of_lt (Nat.add_le_add_right
        (Nat.pow_le_pow_right hb (Nat.le_succ k)) _) ht) prev
    apply avoid h hp (Nat.succ_pos k) (Nat.lt_of_lt_of_le ht lower)
    calc
      n % r.p = d*i % r.p := eq.symm
      _ = d*(i % r.p) % r.p := (Nat.mul_mod_mod ..).symm
      _ = d*(r.inv*b^(k+1)) % r.p := by rw [← e, Nat.mul_mod_mod]
      _ = b^(k+1) % r.p := by rw [← Nat.mul_assoc, ← Nat.mod_mul_mod, inv, Nat.one_mul]

structure Tile where
  row : ProgressionRow
  depth : Nat

def tileOK (b K lo d width : Nat) (t : Tile) : Bool :=
  valid b K lo d t.row && decide (width + t.row.p ≤ t.row.p * 2^t.depth)

def filterBits (a : Nat) : List Tile → Nat → Nat
  | [], acc => acc
  | t :: ts, acc =>
    if acc = 0 then 0 else
      let r := t.row
      filterBits a ts (acc &&& (tile r.p r.mask t.depth >>> ((a*r.inv) % r.p)))

private theorem survives {b K lo d width a j : Nat} {ts : List Tile}
    (hb : 0 < b) (ok : ts.all (tileOK b K lo d width)) (ha : lo ≤ a) (hj : j < width)
    (h : Relaxed b (a+d*j)) {x : Nat} (live : x.testBit j) :
    (filterBits a ts x).testBit j := by
  induction ts generalizing x with
  | nil => exact live
  | cons t ts ih =>
    rw [List.all_cons, Bool.and_eq_true] at ok
    obtain ⟨v, tail⟩ := ok
    simp only [tileOK, Bool.and_eq_true, decide_eq_true_eq] at v
    have ne : x ≠ 0 := by intro e; simp [e] at live
    rw [filterBits, if_neg ne]
    apply ih tail
    rw [Nat.testBit_and, Bool.and_eq_true, Nat.testBit_shiftRight]
    obtain ⟨hp,_,hi,_⟩ := of_decide_eq_true v.1
    refine ⟨live, bit_tile ?_ (pass hb h (by omega) v.1 ?_)⟩
    · have := Nat.mod_lt (a*t.row.inv) (show 0 < t.row.p by omega)
      omega
    · have inv : d*t.row.inv ≡ 1 [MOD t.row.p] := by
        simpa [Nat.ModEq, Nat.mod_eq_of_lt hp] using hi
      apply ((Nat.mod_modEq _ _).add_right j |>.mul_left d).trans
      rw [Nat.mul_add, show d*(a*t.row.inv) = (d*t.row.inv)*a by ac_rfl]
      simpa using (inv.mul_right a).add_right (d*j)

/-- A sparse residual bit is rejected by an explicit proper divisor. -/
structure Hit where
  start : Nat
  index : Nat
  p : Nat
  k : Nat

def hitOK (b d : Nat) (w : Hit) : Bool :=
  let n := w.start + d*w.index
  decide (1 < w.p ∧ 0 < w.k ∧ b^w.k + w.p < n ∧ n % w.p = b^w.k % w.p)

def marks (a : Nat) : List Hit → Nat
  | [] => 0
  | w :: ws => if w.start = a then 2^w.index ||| marks a ws else marks a ws

private theorem marked {b d a j : Nat} {ws : List Hit} (ok : ws.all (hitOK b d))
    (h : Relaxed b (a+d*j)) (bit : (marks a ws).testBit j) : False := by
  induction ws with
  | nil => simp [marks] at bit
  | cons w ws ih =>
    rw [List.all_cons, Bool.and_eq_true] at ok
    rw [marks] at bit
    split at bit
    · rename_i e
      rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at bit
      rcases bit with eq | tail
      · subst a j
        obtain ⟨hp,hk,ht,he⟩ := of_decide_eq_true ok.1
        exact avoid h hp hk ht he
      · exact ih ok.2 tail
    · exact ih ok.2 bit

def leaf (stop : Nat) (ts : List Tile) (ws : List Hit) (a d : Nat) : Bool :=
  let x := filterBits a ts (2^((stop-1-a)/d+1)-1)
  x == 0 || x == marks a ws

theorem certify {b K lo stop width : Nat} {rs : List ProgressionRow}
    {ss : List Split} {ts : List Tile} {ws : List Hit}
    (hb : 0 < b) (ok : rs.all (valid b K lo 1)) (spl : splitChecks rs 1 ss)
    (tiles : ts.all (tileOK b K lo (finalStride 1 ss) width))
    (hits : ws.all (hitOK b (finalStride 1 ss))) (pos : 0 < finalStride 1 ss)
    (span : stop ≤ lo + finalStride 1 ss * width)
    (done : cover (leaf stop ts ws) stop ss lo 1) : EmptyBand b lo stop := by
  intro n lower upper h
  have eq : lo + 1*(n-lo) = n := by omega
  apply cover_sound_of (Relaxed b) (first:=lo) ss ?_ (Nat.le_refl _) spl done (by rwa [eq]) (by rwa [eq])
  · intro r mem
    rw [eq]
    exact pass hb h lower (List.all_eq_true.mp ok r mem) (by rw [Nat.one_mul])
  · intro a j ha lt candidate checked _
    have hj : j < width := by
      by_contra! hn
      have := Nat.mul_le_mul_left (finalStride 1 ss) hn
      omega
    have bound := (Nat.le_div_iff_mul_le pos).2
      (show j * finalStride 1 ss ≤ stop-1-a by rw [Nat.mul_comm]; omega)
    have bit := survives hb tiles ha hj candidate
      (x:=2^((stop-1-a)/finalStride 1 ss+1)-1) (by simp [show j < (stop-1-a)/finalStride 1 ss+1 by omega])
    simp only [leaf, Bool.or_eq_true, beq_iff_eq] at checked
    rcases checked with zero | residual
    · simp [zero] at bit
    · rw [residual] at bit
      exact marked hits candidate bit

#print axioms certify
end PowerCover
