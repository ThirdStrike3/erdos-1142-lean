import EndpointArithmetic

namespace ModularCovers.TestBound.Endpoints
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

def detects (F : Finset Nat) (c : Spec) := ∃ j ∈ F, possible c j = true

theorem last {F : Finset Nat} {x : Nat} (hx : x ∈ F) (sz : F.card ≤ 1)
    {c : Spec} (h : detects F c) : possible c x := by
  obtain ⟨y,hy,t⟩ := h
  have e : y = x := Finset.card_le_one.mp sz y hy x hx
  exact e ▸ t

theorem remove {F : Finset Nat} {x : Nat} {c : Spec} (h : detects F c)
    (skip : ¬possible c x) : detects (F.erase x) c := by
  obtain ⟨y,hy,t⟩ := h
  exact ⟨y,Finset.mem_erase.mpr ⟨by rintro rfl; exact skip t,hy⟩,t⟩

theorem progression {j limit : Nat} (d cap : Nat) (odd : d%2 = 1)
    (stop : limit ≤ d*(2*cap+1)) (lt : j < limit) (o : j%2 = 1) (h : 2*d ∣ 2*j) :
    ∃ n ∈ List.range cap, j = d + (2*d)*n := by
  obtain ⟨k,rfl⟩ := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) h
  rw [Nat.mul_mod,odd,one_mul,Nat.mod_mod] at o
  refine ⟨k/2,List.mem_range.mpr ?_,?_⟩
  · by_contra! he
    exact (Nat.not_le_of_lt lt) (stop.trans (Nat.mul_le_mul_left d (by omega)))
  · conv => lhs; rhs; rw [show k = 1 + 2*(k/2) by omega]
    rw [Nat.mul_add,Nat.mul_one,← Nat.mul_assoc,Nat.mul_comm d 2]

theorem odd_of_58 {j : Nat} (a : j%58 = 29) : j%2 = 1 := by omega
theorem ne87 {j : Nat} (a : j%106 = 53) : j ≠ 87 := by omega

/-- One test must detect rows 5, 6 and 7 together. The other must detect
4, 9, 11 and 14. Neither assignment can also detect both 13 and 15. -/
theorem pair_impossible {x y : Nat} (bx : x < 1876875) (by' : y < 1876875)
    (six : possible r6 x) (four : possible r4 y)
    (both : ∀ c, verified c → possible c x ∨ possible c y) : False := by
  have five := (both r5 v5).resolve_right (fun h => sep4 four (odd5 h).1)
  have seven := (both r7 v7).resolve_right (fun h => sep4 four (sep7 h))
  have dx : 107250 ∣ 2*x := Nat.lcm_dvd (odd6 six).2.1 (odd5 five).2.1
  have ox := (odd6 six).2.2
  obtain ⟨nx,hnx,ex⟩ := progression 53625 17 (by decide) (by decide) bx ox dx
  change x = 53625 + 107250*nx at ex
  have table : ∀ n ∈ List.range 17, let j := 53625+107250*n
      possible r7 j → ¬possible r9 j ∧ ¬possible r11 j ∧ ¬possible r14 j ∧
      (¬possible r13 j ∨ ¬possible r15 j) := by decide +kernel
  have t : ¬possible r9 x ∧ ¬possible r11 x ∧ ¬possible r14 x ∧
      (¬possible r13 x ∨ ¬possible r15 x) := by
    have z := table nx hnx
    dsimp only at z
    rw [← ex] at z
    exact z seven
  have a := rare9 ((both r9 v9).resolve_left t.1)
  have b := rare11 ((both r11 v11).resolve_left t.2.1) a
  have c := rare14 ((both r14 v14).resolve_left t.2.2.1) a (ne87 b)
  have dy : 322770 ∣ 2*y := Nat.lcm_dvd (Nat.lcm_dvd (dbl y 29 a) (dbl y 53 b)) (dbl y 105 c)
  obtain ⟨ny,hny,ey⟩ := progression 161385 6 (by decide) (by decide) by' (odd_of_58 a) dy
  change y = 161385 + 322770*ny at ey
  have tab : ∀ n ∈ List.range 6, let j := 161385+322770*n
      possible r4 j → ¬possible r13 j ∧ ¬possible r15 j := by decide +kernel
  have u := tab ny hny
  dsimp only at u
  rw [← ey] at u
  rcases t.2.2.2 with h|h
  · exact (u four).1 ((both r13 v13).resolve_left h)
  · exact (u four).2 ((both r15 v15).resolve_left h)

theorem lower18 {proper : Bool} {T : Finset Nat} (ok : Sufficient proper T)
    (size : T.card ≤ 18) : ∃ j ∈ T, 1876875 ≤ j := by
  by_contra! small
  let F := T.filter fun j => free j = true
  have sz := reserve ok
  obtain ⟨x,hx,six⟩ := require ok _ v6
  have sub : F ⊆ T := Finset.filter_subset _ _
  obtain ⟨y,hy,four⟩ := remove (x:=x) (require ok _ v4) (fun h => sep4 h (odd6 six).1)
  have left : (F.erase x).card ≤ 1 := by rw [Finset.card_erase_of_mem hx]; omega
  apply pair_impossible (small x (sub hx)) (small y (sub (Finset.mem_of_mem_erase hy))) six four
  intro c v
  by_cases e : possible c x
  · exact .inl e
  · exact .inr (last hy left (remove (require ok _ v) e))

/-- Below 27405, rows 6 and 5 use distinct tests. The third must detect
3, 9 and 14, leaving at least one of rows 0 and 11 undetected. -/
theorem triple_impossible {x y z : Nat} (bx : x < 27405) (by' : y < 27405) (bz : z < 27405)
    (six : possible r6 x) (five : possible r5 y)
    (all : ∀ c, verified c → possible c x ∨ possible c y ∨ possible c z) : False := by
  have dx := (odd6 six).2.1
  have ox := (odd6 six).2.2
  obtain ⟨nx,hnx,ex⟩ := progression 4125 3 (by decide) (by decide) bx ox dx
  change x = 4125 + 8250*nx at ex
  have tx : ∀ n ∈ List.range 3, let j := 4125+8250*n
      ¬possible r0 j ∧ ¬possible r3 j ∧ ¬possible r9 j ∧ ¬possible r11 j ∧
      ¬possible r14 j := by decide +kernel
  have u := tx nx hnx
  dsimp only at u
  rw [← ex] at u
  have dy := (odd5 five).2.1
  have oy := (odd5 five).2.2
  obtain ⟨ny,hny,ey⟩ := progression 429 32 (by decide) (by decide) by' oy dy
  change y = 429 + 858*ny at ey
  have ty : ∀ n ∈ List.range 32, let j := 429+858*n
      ¬possible r3 j ∧ ¬possible r9 j ∧ ¬possible r14 j ∧
      (¬possible r0 j ∨ ¬possible r11 j) := by decide +kernel
  have v := ty ny hny
  dsimp only at v
  rw [← ey] at v
  have three := ((all r3 v3).resolve_left u.2.1).resolve_left v.1
  have nine := ((all r9 v9).resolve_left u.2.2.1).resolve_left v.2.1
  have ft := ((all r14 v14).resolve_left u.2.2.2.2).resolve_left v.2.2.1
  have w : ¬possible r0 z ∧ ¬possible r11 z := by
    by_cases e : z = 87
    · subst z; decide +kernel
    have a := rare9 nine
    have b := rare14 ft a e
    have dz : 6090 ∣ 2*z := Nat.lcm_dvd (dbl z 29 a) (dbl z 105 b)
    obtain ⟨nz,hnz,ez⟩ := progression 3045 4 (by decide) (by decide) bz (odd_of_58 a) dz
    change z = 3045 + 6090*nz at ez
    have tz : ∀ n ∈ List.range 4, let j := 3045+6090*n
        possible r3 j → ¬possible r0 j ∧ ¬possible r11 j := by decide +kernel
    have h := tz nz hnz
    dsimp only at h
    rw [← ez] at h
    exact h three
  rcases v.2.2.2 with h|h
  · exact w.1 (((all r0 v0).resolve_left u.1).resolve_left h)
  · exact w.2 (((all r11 v11).resolve_left u.2.2.2.1).resolve_left h)

theorem lower19 {proper : Bool} {T : Finset Nat} (ok : Sufficient proper T)
    (size : T.card ≤ 19) : ∃ j ∈ T, 27405 ≤ j := by
  by_contra! small
  let F := T.filter fun j => free j = true
  have sz := reserve ok
  have sub : F ⊆ T := Finset.filter_subset _ _
  obtain ⟨x,hx,six⟩ := require ok _ v6
  have bx := small x (sub hx)
  have skip : ¬possible r5 x := by
    intro five
    have d : 107250 ∣ 2*x := Nat.lcm_dvd (odd6 six).2.1 (odd5 five).2.1
    obtain ⟨_,a,_⟩ := progression 53625 0 (by decide) (by decide) bx (odd6 six).2.2 d
    simp at a
  obtain ⟨y,hy,five⟩ := remove (require ok _ v5) skip
  obtain ⟨z,hz,_⟩ := remove (x:=y) (remove (x:=x) (require ok _ v4)
    (fun h => sep4 h (odd6 six).1)) (fun h => sep4 h (odd5 five).1)
  have left : ((F.erase x).erase y).card ≤ 1 := by
    rw [Finset.card_erase_of_mem hy,Finset.card_erase_of_mem hx]
    omega
  apply triple_impossible bx (small y (sub (Finset.mem_of_mem_erase hy)))
    (small z (sub (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz)))) six five
  intro c v
  by_cases e : possible c x
  · exact .inl e
  by_cases f : possible c y
  · exact .inr (.inl f)
  exact .inr (.inr (last hz left (remove (remove (require ok _ v) e) f)))

#print axioms lower18
#print axioms lower19
end ModularCovers.TestBound.Endpoints
