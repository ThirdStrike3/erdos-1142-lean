import ModularCovers

namespace ModularCovers.Four

def Hit (b p j : Nat) : Prop :=
  ∃ k, 0 < k ∧ k < j ∧ (b^j+1)%p = b^k%p

def Joint (ps : List Nat) (j h : Nat) : Prop :=
  ∀ {b p}, Nat.Prime p → Hit b p j → Hit b p h → p ∈ ps

def ev (x : Int) : List Int → Int
  | [] => 0
  | a::l => a + x * ev x l

private def plus : List Int → List Int → List Int
  | [], l => l
  | l, [] => l
  | a::l, b::r => (a+b)::plus l r

private theorem ev_plus (x : Int) (l r : List Int) :
    ev x (plus l r) = ev x l + ev x r := by
  induction l generalizing r with
  | nil => simp [ev, plus]
  | cons a l ih =>
    cases r with
    | nil => simp [ev, plus]
    | cons b r =>
      simp only [plus, ev, ih, Int.mul_add]
      omega

private theorem ev_neg (x : Int) (l : List Int) :
    ev x (l.map Neg.neg) = -ev x l := by
  induction l with
  | nil => simp [ev]
  | cons a l ih => simp [ev, ih, Int.mul_neg]; omega

private theorem shift (x : Int) (l : List Int) (n : Nat) :
    ev x (List.replicate n 0 ++ l) = x^n * ev x l := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, ev, ih, pow_succ', mul_assoc]

private def term (j k : Nat) (u : List Int) :=
  plus (plus (List.replicate j 0 ++ u) u) (List.replicate k 0 ++ u.map Neg.neg)

private theorem ev_term (x : Int) (j k : Nat) (u : List Int) :
    ev x (term j k u) = (x^j+1-x^k)*ev x u := by
  simp only [term, ev_plus, shift, ev_neg, Int.sub_mul, Int.add_mul, Int.one_mul, Int.mul_neg]
  omega

abbrev Cert := List Int × List Int

private def good (n j h k t : Nat) (c : Cert) : Bool :=
  let w := plus (term j k c.1) (term h t c.2)
  w.tail.all (· == 0) && decide (w.headD 0 ∣ (n : Int))

theorem constant (x : Int) (w : List Int) (hw : w.tail.all (· == 0)) :
    ev x w = w.headD 0 := by
  have z (l : List Int) (hl : l.all (· == 0)) : ev x l = 0 := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hl
      simp [ev, hl.1, ih hl.2]
  cases w with
  | nil => rfl
  | cons a l => simp [ev, z l hw]

def tableOK (ps : List Nat) (j h : Nat) (cs : List (List Cert)) : Bool :=
  (List.range (j-1)).all fun i => (List.range (h-1)).all fun l =>
    good (ps.prod ^ 16) j h (i+1) (l+1) ((cs[i]?.getD [])[l]?.getD ([],[]))

theorem joint_of_table {ps : List Nat} {j h : Nat} (cs : List (List Cert))
    (prime : ∀ q ∈ ps, Nat.Prime q) (ok : tableOK ps j h cs) : Joint ps j h := by
  rintro b p hp ⟨k,hk,hkj,ha⟩ ⟨t,ht,hth,hb⟩
  have fg := List.all_eq_true.mp (List.all_eq_true.mp ok (k-1)
    (List.mem_range.mpr (by omega))) (t-1) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel hk, Nat.sub_add_cancel ht] at fg
  simp only [good, Bool.and_eq_true, decide_eq_true_eq] at fg
  have hd := fg.2
  rw [← constant (b : Int) _ fg.1, ev_plus, ev_term, ev_term] at hd
  have f : (p : Int) ∣ (b : Int)^j+1-(b : Int)^k := by
    simpa using (Nat.modEq_iff_dvd.mp (show b^k ≡ b^j+1 [MOD p] from ha.symm))
  have g : (p : Int) ∣ (b : Int)^h+1-(b : Int)^t := by
    simpa using (Nat.modEq_iff_dvd.mp (show b^t ≡ b^h+1 [MOD p] from hb.symm))
  have dv : (p : Int) ∣ ((ps.prod ^ 16 : Nat) : Int) :=
    dvd_trans (Int.dvd_add (Int.dvd_mul_of_dvd_left f) (Int.dvd_mul_of_dvd_left g)) hd
  have H := hp.dvd_of_dvd_pow (Int.natCast_dvd_natCast.mp dv)
  clear fg hd dv ok
  induction ps with
  | nil => exact (hp.not_dvd_one H).elim
  | cons q qs ih =>
    change p ∣ q * qs.prod at H
    rcases hp.dvd_mul.mp H with hq|hs
    · exact List.mem_cons.mpr (.inl ((Nat.prime_dvd_prime_iff_eq hp (prime q (by simp))).mp hq))
    · exact List.mem_cons.mpr (.inr (ih (fun r hr => prime r (by simp [hr])) hs))

/-- Linear combinations for bounding both the prime and its residue. -/
def combo (j h k t : Nat) (c : Cert) :=
  plus (term j k c.1) (term h t c.2)

theorem combo_dvd {b p j h k t : Nat} (c : Cert)
    (a : b^j+1 ≡ b^k [MOD p]) (e : b^h+1 ≡ b^t [MOD p]) :
    (p : Int) ∣ ev (b : Int) (combo j h k t c) := by
  rw [combo,ev_plus,ev_term,ev_term]
  have f : (p : Int) ∣ (b : Int)^j+1-(b : Int)^k := by
    simpa using Nat.modEq_iff_dvd.mp a.symm
  have g : (p : Int) ∣ (b : Int)^h+1-(b : Int)^t := by
    simpa using Nat.modEq_iff_dvd.mp e.symm
  exact Int.dvd_add (Int.dvd_mul_of_dvd_left f) (Int.dvd_mul_of_dvd_left g)

theorem eval_low (x : Int) (w : List Int) (hw : w.tail.tail.all (· == 0)) :
    ev x w = w.headD 0 + x * w.tail.headD 0 := by
  cases w with
  | nil => simp [ev]
  | cons a l => simp [ev,constant x l hw]

end ModularCovers.Four
