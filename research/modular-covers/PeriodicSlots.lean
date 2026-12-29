import Mathlib.Data.List.Sort
import ModularCovers

namespace ModularCovers.Periodic

abbrev Slot := Nat × Nat

def Hit (s : Slot) (j : Nat) : Prop :=
  ∃ k, 0 < k ∧ k < j ∧ s.1^j + 1 ≡ s.1^k [MOD s.2]

def test (s : Slot) (j : Nat) : Bool :=
  let y := (s.1^j+1)%s.2
  (List.range' 1 (j-1)).any fun k => y == s.1^k%s.2

theorem test_iff (s : Slot) (j : Nat) : test s j ↔ Hit s j := by
  simp only [test, List.any_eq_true, List.mem_range', beq_iff_eq, Hit, Nat.ModEq]
  constructor
  · rintro ⟨k,⟨i,hi,e⟩,h⟩
    exact ⟨k, by omega, by omega,h⟩
  · rintro ⟨k,hk,l,e⟩
    exact ⟨k,⟨k-1,by omega,by omega⟩,e⟩

def period (s : Slot) : Nat :=
  ((List.range' 1 s.2).find? fun d => s.1^d%s.2 == 1%s.2).getD 1

abbrev Pattern := Nat × List Nat

def bad (s : Slot) : Pattern :=
  let d := period s
  let xs := (List.range' 1 d).map fun k => s.1^k%s.2
  (d,(List.range d).filter fun r => !xs.contains ((s.1^r+1)%s.2))

def valid (s : Slot) (n : Nat) :=
  decide (0 < period s ∧ period s ≤ n ∧ s.1^(period s)%s.2 = 1%s.2)

theorem miss {s : Slot} {j n : Nat} (v : valid s n) (gt : n < j) (no : ¬ Hit s j) :
    j % (bad s).1 ∈ (bad s).2 := by
  obtain ⟨pos,le,e⟩ := of_decide_eq_true v
  let d := period s
  have cyc : s.1^d ≡ 1 [MOD s.2] := e
  have h := (cyc.pow (j/d)).mul_left (s.1^(j%d))
  rw [one_pow,mul_one,← pow_mul,← pow_add,Nat.mod_add_div] at h
  simp only [bad, List.mem_filter, List.mem_range, Bool.not_eq_true',Bool.eq_false_iff]
  refine ⟨Nat.mod_lt _ pos,?_⟩
  intro mem
  obtain ⟨k,hk,eq⟩ := List.mem_map.mp (List.contains_iff_mem.mp mem)
  obtain ⟨i,hi,ei⟩ := List.mem_range'.mp hk
  exact no ⟨k,by omega,by omega,(h.add_right 1).trans eq.symm⟩

def excluded (prev : List Slot) : List Pattern → Bool
  | [] => false
  | (d,rs)::xs => rs.all fun r =>
    prev.any (fun t => r % (d.gcd t.2) != t.1 % (d.gcd t.2)) ||
      excluded ((r,d)::prev) xs

theorem exclude_sound (j : Nat) (prev : List Slot) (xs : List Pattern)
    (h : excluded prev xs) (a : ∀ t ∈ prev, t.1 = j%t.2)
    (b : ∀ t ∈ xs, j%t.1 ∈ t.2) : False := by
  induction xs generalizing prev with
  | nil => simp [excluded] at h
  | cons t xs ih =>
    obtain ⟨d,rs⟩ := t
    rw [excluded] at h
    have z := List.all_eq_true.mp h _ (b (d,rs) (by simp))
    rcases Bool.or_eq_true _ _ |>.mp z with w|w
    · obtain ⟨t,ht,ne⟩ := List.any_eq_true.mp w
      simp only [a t ht,Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_left d t.2),
        Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_right d t.2),bne_self_eq_false] at ne
      contradiction
    · apply ih _ w
      · intro t ht
        rcases List.mem_cons.mp ht with rfl|ht
        · rfl
        · exact a _ ht
      · exact fun t ht => b t (List.mem_cons_of_mem _ ht)

def check (ss : List Slot) (n : Nat) : Bool :=
  (ss.all fun s => valid s n) &&
  ((List.range' 2 (n-1)).all fun j => ss.any fun s => test s j) &&
  excluded [] ((ss.map bad).insertionSort (fun a b => a.2.length ≤ b.2.length))

theorem check_sound {ss : List Slot} {n : Nat} (ok : check ss n)
    (j : Nat) (lo : 2 ≤ j) : ∃ s ∈ ss, Hit s j := by
  simp only [check,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,test_iff] at ok
  by_cases e : j ≤ n
  · exact ok.1.2 j (List.mem_range'.mpr ⟨j-2,by omega,by omega⟩)
  by_contra h
  apply exclude_sound j _ _ ok.2 (by simp)
  intro t ht
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ((List.mem_insertionSort _).mp ht)
  exact miss (ok.1.1 s hs) (by omega) fun hit => h ⟨s,hs,hit⟩

end ModularCovers.Periodic
