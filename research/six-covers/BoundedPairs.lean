import Mathlib.Data.Nat.Prime.Int
import AnchorLift

namespace ModularCovers.Eliminate
open AnchorPattern Four

abbrev Poly := List Int

def ev (x : Int) : Poly → Int
  | [] => 0
  | a::f => a + x * ev x f

def plus : Poly → Poly → Poly
  | [], g => g
  | f, [] => f
  | a::f, b::g => (a+b)::plus f g

theorem ev_plus (x : Int) (f g : Poly) :
    ev x (plus f g) = ev x f + ev x g := by
  induction f generalizing g with
  | nil => simp [ev,plus]
  | cons a f ih =>
    cases g with
    | nil => simp [ev,plus]
    | cons b g => simp only [plus,ev,ih,Int.mul_add]; omega

def scale (c : Int) (f : Poly) := f.map fun a => c*a

theorem ev_scale (x c : Int) (f : Poly) :
    ev x (scale c f) = c * ev x f := by
  induction f with
  | nil => simp [scale,ev]
  | cons a f ih =>
    change c*a + x*ev x (scale c f) = c*(a+x*ev x f)
    rw [ih,Int.mul_add,Int.mul_left_comm x c]

def mono (j : Nat) (v : Int) := List.replicate j (0:Int) ++ [v]

theorem ev_mono (x : Int) (j : Nat) (v : Int) :
    ev x (mono j v) = x^j*v := by
  induction j with
  | zero => simp [mono,ev]
  | succ j ih =>
    have h : mono (j+1) v = 0::mono j v := by simp [mono,List.replicate_succ]
    rw [h,ev,ih,pow_succ',Int.mul_assoc,zero_add]

def tri (j k : Nat) := plus (mono j 1) (plus [1] (mono k (-1)))

theorem ev_tri (x : Int) (j k : Nat) :
    ev x (tri j k) = x^j+1-x^k := by
  simp only [tri,ev_plus,ev_mono,ev]
  simp [sub_eq_add_neg,add_assoc]

def constant (M : Nat) (f : Poly) : Bool :=
  let a := (f.headD 0).natAbs
  decide (0 < a ∧ a ≤ M) && f.tail.all (· == 0)

theorem constant_sound {M p : Nat} {x : Int} {f : Poly}
    (d : (p:Int) ∣ ev x f) (ok : constant M f) : p ≤ M := by
  have z (g : Poly) (h : g.all (· == 0)) : ev x g = 0 := by
    induction g with
    | nil => rfl
    | cons a g ih =>
      simp only [List.all_cons,Bool.and_eq_true,beq_iff_eq] at h
      simp [ev,h.1,ih h.2]
  cases f with
  | nil => simp [constant] at ok
  | cons a f =>
    simp only [constant,List.headD_cons,List.tail_cons,Bool.and_eq_true,decide_eq_true_eq] at ok
    rw [ev,z f ok.2,mul_zero,add_zero,← Int.dvd_natAbs,Int.natCast_dvd_natCast] at d
    exact (Nat.le_of_dvd ok.1.1 d).trans ok.1.2

def raw (f g : Poly) : Poly :=
  if f.headD 0 == 0 then f
  else plus (scale (g.headD 0) f) (scale (-(f.headD 0)) g)

def norm (f : Poly) : Nat × Poly :=
  let a := f.foldl (fun n c => n.gcd c.natAbs) 0
  (a, if a ≤ 1 then f else f.map fun c => c/(a:Int))

def step (M : Nat) (f g : Poly) (k : Poly → Poly → Bool) : Bool :=
  let w := raw f g
  let v := norm w.tail
  decide (w.headD 0 = 0 ∧ 0 < v.1 ∧ v.1 ≤ M) &&
    (scale v.1 v.2 == w.tail) && k v.2 g

theorem step_sound {M p : Nat} {x : Int} {f g : Poly} {k : Poly → Poly → Bool}
    (hp : p.Prime) (nz : ¬ (p:Int) ∣ x)
    (df : (p:Int) ∣ ev x f) (dg : (p:Int) ∣ ev x g)
    (ok : step M f g k)
    (ih : ∀ f g, (p:Int) ∣ ev x f → (p:Int) ∣ ev x g → k f g → p ≤ M) :
    p ≤ M := by
  have d : (p:Int) ∣ ev x (raw f g) := by
    unfold raw
    split
    · exact df
    · rw [ev_plus,ev_scale,ev_scale]
      exact Int.dvd_add (Int.dvd_mul_of_dvd_right df) (Int.dvd_mul_of_dvd_right dg)
  have tail (l : Poly) (h : l.headD 0 = 0) : ev x l = x * ev x l.tail := by
    cases l with
    | nil => simp [ev]
    | cons a l => simp [ev,show a = 0 from h]
  simp only [step,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨hw,pos,le⟩,eq⟩,child⟩ := ok
  rw [tail _ hw, ← eq,ev_scale] at d
  have prime := Nat.prime_iff_prime_int.mp hp
  have e := (prime.dvd_or_dvd d).resolve_left nz
  rcases prime.dvd_or_dvd e with ha|hb
  · exact (Nat.le_of_dvd pos (Int.natCast_dvd_natCast.mp ha)).trans le
  · exact ih _ _ hb dg child

def go (M : Nat) : Nat → Poly → Poly → Bool
  | 0, _, _ => false
  | n+1, f, g =>
    constant M f || constant M g ||
    if g.headD 0 == 0 || (f.headD 0 != 0 && f.length < g.length)
    then step M g f (go M n) else step M f g (go M n)

theorem go_sound {M p : Nat} {x : Int} (hp : p.Prime) (nz : ¬ (p:Int) ∣ x)
    (n : Nat) (f g : Poly) (df : (p:Int) ∣ ev x f) (dg : (p:Int) ∣ ev x g)
    (ok : go M n f g) : p ≤ M := by
  induction n generalizing f g with
  | zero => simp [go] at ok
  | succ n ih =>
    simp only [go,Bool.or_eq_true] at ok
    rcases ok with (a|a)|a
    · exact constant_sound df a
    · exact constant_sound dg a
    · split at a
      · exact step_sound hp nz dg df a ih
      · exact step_sound hp nz df dg a ih

def boundedCheck (M i j : Nat) : Bool :=
  (List.range' 1 (i-1)).all fun k => (List.range' 1 (j-1)).all fun t =>
    go M (i+j+2) (tri i k) (tri j t)

theorem bounded_sound {M i j : Nat} (ok : boundedCheck M i j) : Bounded M i j := by
  rintro p b hp ⟨k,hk,ki,e⟩ ⟨t,ht,tj,u⟩
  have nz : ¬ (p:Int) ∣ (b:Int) := by
    intro h
    have z := Nat.modEq_zero_iff_dvd.mpr (Int.natCast_dvd_natCast.mp h)
    have bad := ((z.pow i).add_right 1).symm.trans (Nat.ModEq.trans e (z.pow k))
    change (0^i+1)%p = 0^k%p at bad
    simp [zero_pow (by omega : i ≠ 0),zero_pow hk.ne',Nat.mod_eq_of_lt hp.one_lt] at bad
  have a := List.all_eq_true.mp ok k (List.mem_range'.mpr ⟨k-1,by omega,by omega⟩)
  have c := List.all_eq_true.mp a t (List.mem_range'.mpr ⟨t-1,by omega,by omega⟩)
  refine go_sound hp nz _ _ _ ?_ ?_ c
  · rw [ev_tri]
    simpa using Nat.modEq_iff_dvd.mp (show b^k ≡ b^i+1 [MOD p] from e.symm)
  · rw [ev_tri]
    simpa using Nat.modEq_iff_dvd.mp (show b^t ≡ b^j+1 [MOD p] from u.symm)

#print axioms bounded_sound
end ModularCovers.Eliminate
