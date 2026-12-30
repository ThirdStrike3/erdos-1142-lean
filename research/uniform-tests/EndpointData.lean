import EndpointRows
import SharpTriple

namespace ModularCovers.TestBound.Endpoints
-- The suffix is the zero-based index in the lexicographically sorted
-- auxiliary triples of minimum.py. Only eleven of the sixteen are needed.
-- The base for r6 reuses the smaller CRT representative in SharpTriple.
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

def r0 : Spec := ⟨(6394,[7, 11, 43],27), 99, [27],
  [(6, [3]), (5, [0, 2, 3]), (42, [21])]⟩

theorem v0 : verified r0 := by
  unfold verified Good
  decide +kernel

def r3 : Spec := ⟨(14388,[7, 23, 47],39), 99, [],
  [(6, [3]), (11, [1, 4, 5, 6, 7, 10]), (23, [3, 5, 6, 7, 10, 11, 12, 13, 16, 17, 18, 20])]⟩

theorem v3 : verified r3 := by
  unfold verified Good
  decide +kernel

def r4 : Spec := ⟨(40148,[7, 23, 193],27), 99, [27],
  [(6, [3]), (11, [1, 4, 5, 6, 7, 10]), (48, [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 17, 18, 19, 22, 24, 26, 29, 30, 31, 34, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47])]⟩

theorem v4 : verified r4 := by
  unfold verified Good
  decide +kernel

def r5 : Spec := ⟨(19358,[7, 23, 79],429), 99, [],
  [(6, [3]), (22, [11]), (78, [39])]⟩

theorem v5 : verified r5 := by
  unfold verified Good
  decide +kernel

def r6 : Spec := ⟨(27730,[7, 23, 251],4125), 250, [],
  [(6, [3]), (22, [11]), (250, [125])]⟩

set_option exponentiation.threshold 5000 in
theorem v6 : verified r6 := by
  refine ⟨?_,by decide +kernel⟩
  refine ⟨by decide,by decide,by decide,by decide +kernel,by decide,?_⟩
  apply Bool.eq_false_iff.mpr
  intro a
  obtain ⟨s,hs,e⟩ := List.any_eq_true.mp a
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hs
  obtain ⟨k,_,_,z⟩ := (Periodic.test_iff _ _).mp e
  have m := Nat.mod_modEq Sharp.b p
  exact Sharp.failure ⟨p,hp,k,((m.pow 4125).symm.add_right 1).trans (z.trans (m.pow k))⟩

def r7 : Spec := ⟨(6015964,[7, 23, 19381],165), 99, [],
  [(6, [3]), (22, [11]), (68, [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 32, 34, 36, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 65, 66, 67])]⟩

theorem v7 : verified r7 := by
  have pr : Nat.Prime 19381 := by
    refine Nat.prime_def_le_sqrt.mpr ⟨by decide,?_⟩
    have small : ∀ m ∈ List.range 140, 2 ≤ m → ¬m ∣ 19381 := by decide +kernel
    have lim : Nat.sqrt 19381 < 140 := by decide +kernel
    exact fun m lo hi => small m (List.mem_range.mpr (by omega)) lo
  refine ⟨?_,by decide +kernel⟩
  refine ⟨by decide,by decide,by decide,?_,by decide,by decide +kernel⟩
  intro p hp
  change p ∈ [7,23,19381] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl
  · decide
  · decide
  · exact ⟨pr,by decide⟩

def r9 : Spec := ⟨(35444,[7, 47, 59],87), 99, [],
  [(6, [3]), (23, [3, 5, 6, 7, 10, 11, 12, 13, 16, 17, 18, 20]), (58, [29])]⟩

theorem v9 : verified r9 := by
  unfold verified Good
  decide +kernel

def r11 : Spec := ⟨(66041,[7, 47, 107],39), 106, [39, 63, 81],
  [(6, [3]), (23, [3, 5, 6, 7, 10, 11, 12, 13, 16, 17, 18, 20]), (106, [53])]⟩

theorem v11 : verified r11 := by
  unfold verified Good
  decide +kernel

def r13 : Spec := ⟨(69989,[7, 47, 167],39), 99, [],
  [(6, [3]), (23, [3, 5, 6, 7, 10, 11, 12, 13, 16, 17, 18, 20]), (83, [1, 2, 4, 5, 7, 9, 10, 14, 17, 18, 19, 24, 25, 26, 27, 28, 29, 31, 35, 39, 41, 42, 44, 48, 52, 54, 55, 56, 57, 58, 59, 64, 65, 66, 69, 73, 74, 76, 78, 79, 81, 82])]⟩

theorem v13 : verified r13 := by
  unfold verified Good
  decide +kernel

def r14 : Spec := ⟨(135131,[7, 47, 211],39), 210, [39, 57, 87, 135, 177],
  [(6, [3]), (23, [3, 5, 6, 7, 10, 11, 12, 13, 16, 17, 18, 20]), (210, [105])]⟩

theorem v14 : verified r14 := by
  unfold verified Good
  decide +kernel

def r15 : Spec := ⟨(174940,[7, 47, 307],39), 153, [87],
  [(6, [3]), (23, [3, 5, 6, 7, 10, 11, 12, 13, 16, 17, 18, 20]), (153, [0, 1, 2, 4, 5, 8, 9, 10, 13, 16, 18, 19, 23, 24, 29, 31, 35, 37, 38, 39, 40, 46, 48, 50, 51, 53, 55, 57, 60, 61, 62, 63, 64, 65, 67, 68, 69, 72, 73, 80, 81, 84, 85, 86, 88, 89, 90, 91, 92, 93, 96, 98, 100, 102, 103, 105, 107, 113, 114, 115, 116, 118, 122, 124, 129, 130, 134, 135, 137, 140, 143, 144, 145, 148, 149, 151, 152])]⟩

theorem v15 : verified r15 := by
  unfold verified Good
  decide +kernel

#print axioms v6
end ModularCovers.TestBound.Endpoints
