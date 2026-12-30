import TripleJoint

namespace ModularCovers.TestBound
open Periodic

def tests : List Nat := [2,3,4,5,6,7,9,11,13,15,18,21,30,33,78,99,13833,1876875]

def anchors : List Slot := [(2,3),(3,7),(5,7),(4,13)]

def first (a : Slot) : Nat × Nat × Nat :=
  if a.2 == 3 then (3,5,7) else if a.2 == 7 then (3,4,9) else (3,4,5)

def gap (ss : List Slot) (j : Nat) := !(ss.any fun s => test s j)

def two (a v : Slot) : Nat × Nat :=
  let l := ([3,4,5,6,9,15,18,33] : List Nat).filter (gap [a,v])
  (l.headD 0,l[1]?.getD 0)

def allLate (ss : List Slot) : Bool :=
  (ss.all fun s => valid s 128) &&
  ((List.range' 10 119).all fun j => ss.any fun s => test s j) &&
  excluded [] (ss.map bad)

theorem late_sound {ss : List Slot} (ok : allLate ss)
    {j : Nat} (lo : 10 ≤ j) : ∃ s ∈ ss, Hit s j := by
  simp only [allLate,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,test_iff] at ok
  by_cases e : j ≤ 128
  · exact ok.1.2 j (List.mem_range'.mpr ⟨j-10,by omega,by omega⟩)
  by_contra h
  apply exclude_sound j _ _ ok.2 (by simp)
  intro t ht
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ht
  exact miss (ok.1.1 s hs) (by omega) fun hit => h ⟨s,hs,hit⟩

-- A conservative test. A true result is allowed when the period is unavailable.
def probe (s : Slot) (j : Nat) : Bool :=
  if j ≤ 99 then test s j
  else if valid s j then (bad s).2.contains (j%(bad s).1) == false
  else true

theorem probe_of_hit {s : Slot} {j : Nat} (h : Hit s j) : probe s j := by
  unfold probe
  split
  · exact (test_iff _ _).mpr h
  split
  next v =>
    obtain ⟨pos,_,e⟩ := of_decide_eq_true v
    obtain ⟨k,hk,_,eq⟩ := h
    let d := period s
    have cyc : s.1^d ≡ 1 [MOD s.2] := e
    have red (n : Nat) : s.1^n ≡ s.1^(n%d) [MOD s.2] := by
      have a := (cyc.pow (n/d)).mul_left (s.1^(n%d))
      rwa [one_pow,mul_one,← pow_mul,← pow_add,Nat.mod_add_div] at a
    let i := (k-1)%d
    have eqk : s.1^(1+i) ≡ s.1^k [MOD s.2] := by
      have a := (red (k-1)).symm.mul_left (s.1^1)
      rwa [← pow_add,← pow_add,show 1+(k-1)=k by omega] at a
    have w := (eqk.trans eq.symm).trans ((red j).add_right 1)
    have ni : ¬ j%(bad s).1 ∈ (bad s).2 := by
      intro z
      have m := (List.mem_filter.mp z).2
      have mem : ((s.1^(j%d)+1)%s.2) ∈
          (List.range' 1 d).map (fun t => s.1^t%s.2) :=
        List.mem_map.mpr ⟨1+i,List.mem_range'.mpr ⟨i,Nat.mod_lt _ pos,by simp⟩,w⟩
      have c := List.contains_iff_mem.mpr mem
      change (!(List.map (fun t => s.1^t % s.2) (List.range' 1 d)).contains
        ((s.1^(j%d)+1)%s.2)) = true at m
      rw [c] at m
      contradiction
    simpa using ni
  · rfl

def lastCheck (ts : List Nat) (a v w : Slot) : Bool :=
  !(ts.all fun j => [a,v,w].any fun s => probe s j) || allLate [a,v,w]

def middleCheck (ts : List Nat) (a v : Slot) : Bool :=
  let i := (two a v).1
  let j := (two a v).2
  allLate [a,v] ||
    (decide (i ∈ ts ∧ i ≤ 9 ∧ j ∈ ts) &&
     gap [a,v] i && gap [a,v] j && known i j &&
     (roots i j).all (lastCheck ts a v))

def pairCheck (ts : List Nat) (a : Slot) (i j : Nat) : Bool :=
  known i j && (roots i j).all (middleCheck ts a)

def initial (ts : List Nat) (a : Slot) : Bool :=
  let (i,j,k) := first a
  ([i,j,k].all fun t => decide (t ∈ ts ∧ t ≤ 9) && !test a t) &&
  pairCheck ts a i j && pairCheck ts a i k && pairCheck ts a j k

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem verified : anchors.all (initial tests) = true := by decide +kernel

#print axioms verified
end ModularCovers.TestBound
