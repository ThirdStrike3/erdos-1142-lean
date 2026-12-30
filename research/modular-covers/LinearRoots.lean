import FourBezout
import PeriodicSlots

namespace ModularCovers.LinearRoots
open Four Periodic

abbrev Cell := List Nat × Cert × Cert
abbrev Data := List (List Cell)
abbrev Key := (Nat × Nat) × List Slot

private def tuples : List Nat → List Slot
  | x::p::l => (x,p)::tuples l
  | _ => []

private def ints (s : String) := (s.splitOn " ").filterMap String.toInt?
private def nums (s : String) := (s.splitOn " ").filterMap String.toNat?

def parse (raw : String) : List (Key × Data) :=
  (raw.splitOn "\n").filterMap fun s =>
    match s.trimAscii.toString.splitOn ";" with
    | a::b::l =>
      let i := (nums a).headD 0
      let j := ((nums a)[1]?).getD 0
      let certs : List Cell := l.filterMap fun u =>
        match u.splitOn ":" with
        | [ps,x,y,z,w] => some (nums ps,(ints x,ints y),(ints z,ints w))
        | _ => none
      some (((i,j),tuples (nums b)),
        (List.range (i-1)).map fun k => (certs.drop (k*(j-1))).take (j-1))
    | _ => none

def primeCheck (p : Nat) : Bool :=
  2 ≤ p && (List.range (p.sqrt+1)).all (fun i => i < 2 || p%i != 0)

theorem prime_sound {p : Nat} (ok : primeCheck p) : Nat.Prime p := by
  simp only [primeCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Bool.or_eq_true, bne_iff_ne] at ok
  exact Nat.prime_def_le_sqrt.mpr ⟨ok.1,fun i hi le d =>
    ((ok.2 i (by omega)).resolve_left (by omega)) (Nat.mod_eq_zero_of_dvd d)⟩

/-- For a nonzero slope modulo p, one listed solution suffices. -/
def affine (a m : Int) (roots : List Slot) (p : Nat) : Bool :=
  decide (¬(p : Int) ∣ m) &&
  roots.any fun s => s.2 == p && s.1 < p && decide ((p : Int) ∣ a + s.1*m)

theorem affine_sound {a m : Int} {roots : List Slot} {p b : Nat}
    (hp : p.Prime) (lin : (p : Int) ∣ a + b*m) (ok : affine a m roots p) :
    (b%p,p) ∈ roots := by
  simp only [affine,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true,beq_iff_eq] at ok
  obtain ⟨nd,⟨x,q⟩,hx,⟨rfl,lt⟩,e⟩ := ok
  have h := Int.dvd_sub lin e
  rw [add_sub_add_left_eq_sub,← Int.sub_mul,Int.natCast_dvd,Int.natAbs_mul] at h
  have d := (hp.dvd_mul.mp h).resolve_right (fun t => nd (Int.natCast_dvd.mpr t))
  have z := Nat.modEq_iff_dvd.mpr (Int.natCast_dvd.mpr d)
  change x % _ = b % _ at z
  rw [← z,Nat.mod_eq_of_lt lt]
  exact hx

def scan (j h k t : Nat) (roots : List Slot) (p : Nat) : Bool :=
  (List.range p).all fun x =>
    !((x^j+1)%p == x^k%p && (x^h+1)%p == x^t%p) || roots.contains (x,p)

/-- The two combinations give a constant and an affine polynomial.
If its slope vanishes, the residue check is local to this inner pair. -/
def check (j h k t : Nat) (roots : List Slot) (c : Cell) : Bool :=
  let w := combo j h k t c.2.1
  let l := combo j h k t c.2.2
  w.tail.all (· == 0) && decide (w.headD 0 ∣ (c.1.prod ^ 16 : Nat) : Prop) &&
  l.tail.tail.all (· == 0) &&
  c.1.all fun p => primeCheck p &&
    (affine (l.headD 0) (l.tail.headD 0) roots p || scan j h k t roots p)

theorem member {p : Nat} (hp : p.Prime) (ps : List Nat)
    (pr : ∀ q ∈ ps, Nat.Prime q) (h : p ∣ ps.prod) : p ∈ ps := by
  induction ps with
  | nil => exact (hp.not_dvd_one h).elim
  | cons q qs ih =>
    change p ∣ q * qs.prod at h
    rcases hp.dvd_mul.mp h with hq|hs
    · exact List.mem_cons.mpr (.inl ((Nat.prime_dvd_prime_iff_eq hp (pr q (by simp))).mp hq))
    · exact List.mem_cons.mpr (.inr (ih (fun r hr => pr r (by simp [hr])) hs))

theorem check_sound {j h k t p b : Nat} {roots : List Slot} {c : Cell}
    (hp : p.Prime) (f : b^j+1 ≡ b^k [MOD p]) (g : b^h+1 ≡ b^t [MOD p])
    (ok : check j h k t roots c) : (b%p,p) ∈ roots := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨⟨⟨zero,dv⟩,lin⟩,all⟩ := ok
  have z := combo_dvd c.2.1 f g
  rw [constant _ _ (List.all_eq_true.mpr zero)] at z
  have d := hp.dvd_of_dvd_pow (Int.natCast_dvd_natCast.mp (dvd_trans z dv))
  have yes := all p (member hp _ (fun q hq => prime_sound (all q hq).1) d)
  rcases Bool.or_eq_true_iff.mp yes.2 with a|s
  · have l := combo_dvd c.2.2 f g
    rw [eval_low _ _ (List.all_eq_true.mpr lin)] at l
    exact affine_sound hp l a
  · have e := Nat.mod_modEq b p
    have u := ((e.pow j).add_right 1).trans (f.trans (e.pow k).symm)
    have v := ((e.pow h).add_right 1).trans (g.trans (e.pow t).symm)
    have r := List.all_eq_true.mp s _ (List.mem_range.mpr (Nat.mod_lt b hp.pos))
    have w := Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr u,beq_iff_eq.mpr v⟩
    exact List.contains_iff_mem.mp ((Bool.or_eq_true_iff.mp r).resolve_left (by rw [w]; decide))

def validate (key : Key) (cs : Data) : Bool :=
  (List.range (key.1.1-1)).all fun i => (List.range (key.1.2-1)).all fun l =>
    check key.1.1 key.1.2 (i+1) (l+1) key.2 ((cs[i]?.getD [])[l]?.getD ([],([],[]),([],[])))

theorem sound {key : Key} {cs : Data} {p b : Nat}
    (hp : p.Prime) (a : Four.Hit b p key.1.1) (e : Four.Hit b p key.1.2)
    (ok : validate key cs) : (b%p,p) ∈ key.2 := by
  obtain ⟨k,hk,hj,f⟩ := a
  obtain ⟨t,ht,hh,g⟩ := e
  have z := List.all_eq_true.mp (List.all_eq_true.mp ok (k-1)
    (List.mem_range.mpr (by omega))) (t-1) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel hk,Nat.sub_add_cancel ht] at z
  exact check_sound hp f g z

end ModularCovers.LinearRoots
