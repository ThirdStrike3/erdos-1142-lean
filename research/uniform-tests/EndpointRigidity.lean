import EndpointLower

namespace ModularCovers.TestBound.Endpoints

/-- At the optimum endpoint, the second largest test is at least 13833. -/
theorem rigidity18 {proper : Bool} {T : Finset Nat} (ok : Sufficient proper T)
    (sz : T.card ≤ 18) (bound : ∀ j ∈ T, j ≤ 1876875) :
    1876875 ∈ T ∧ ∃ y ∈ T, 13833 ≤ y ∧ y < 1876875 := by
  obtain ⟨m,hm,lo⟩ := lower18 ok sz
  have eq := Nat.le_antisymm (bound m hm) lo
  subst m
  let F := T.filter fun j => free j = true
  have top : 1876875 ∈ F := Finset.mem_filter.mpr ⟨hm,by decide⟩
  have card : 16 + F.card ≤ T.card := reserve ok
  have one : (F.erase 1876875).card ≤ 1 := by
    rw [Finset.card_erase_of_mem top]
    omega
  obtain ⟨y,hy,four⟩ := remove (x:=1876875) (require ok _ v4) (by decide +kernel)
  have h := Finset.mem_erase.mp hy
  have mem := (Finset.mem_filter.mp h.2).1
  refine ⟨hm,y,mem,?_,lt_of_le_of_ne (bound y mem) h.1⟩
  by_contra! small
  have nine := last hy one (remove (x:=1876875) (require ok _ v9) (by decide +kernel))
  have eleven := last hy one (remove (x:=1876875) (require ok _ v11) (by decide +kernel))
  have a := rare9 nine
  have b := rare11 eleven a
  have d : 3074 ∣ 2*y := Nat.lcm_dvd (dbl y 29 a) (dbl y 53 b)
  obtain ⟨n,hn,e⟩ := progression 1537 4 (by decide) (by decide) small (odd_of_58 a) d
  have tab : ∀ i ∈ List.range 4, ¬possible r4 (1537+3074*i) := by decide +kernel
  exact tab n hn (e ▸ four)

/-- At the optimum endpoint, 22737 is compulsory and the third largest
test is at least 4125. The witness for row 6 has just three possibilities. -/
theorem rigidity19 {proper : Bool} {T : Finset Nat} (ok : Sufficient proper T)
    (sz : T.card ≤ 19) (bound : ∀ j ∈ T, j ≤ 27405) :
    27405 ∈ T ∧ 22737 ∈ T ∧ ∃ x ∈ T, x ∈ [4125,12375,20625] := by
  obtain ⟨m,hm,lo⟩ := lower19 ok sz
  have eq := Nat.le_antisymm (bound m hm) lo
  subst m
  let F := T.filter fun j => free j = true
  have top : 27405 ∈ F := Finset.mem_filter.mpr ⟨hm,by decide⟩
  have sub : F ⊆ T := Finset.filter_subset _ _
  obtain ⟨x,hx,six⟩ := remove (x:=27405) (require ok _ v6) (by decide +kernel)
  have mx := sub (Finset.mem_of_mem_erase hx)
  have bx := lt_of_le_of_ne (bound x mx) (Finset.mem_erase.mp hx).1
  obtain ⟨nx,hnx,ex⟩ := progression 4125 3 (by decide) (by decide) bx
    (odd6 six).2.2 (odd6 six).2.1
  have tx : ∀ i ∈ List.range 3, let j := 4125+8250*i
      j ∈ [4125,12375,20625] ∧ ¬possible r5 j ∧ ¬possible r11 j := by decide +kernel
  have u := tx nx hnx
  dsimp only at u
  change x = 4125+8250*nx at ex
  rw [← ex] at u
  have card : 16 + F.card ≤ T.card := reserve ok
  have one : ((F.erase 27405).erase x).card ≤ 1 := by
    rw [Finset.card_erase_of_mem hx,Finset.card_erase_of_mem top]
    omega
  obtain ⟨y,hy,five⟩ := remove (remove (x:=27405) (require ok _ v5) (by decide +kernel)) u.2.1
  have eleven := last hy one (remove (remove (x:=27405)
    (require ok _ v11) (by decide +kernel)) u.2.2)
  have my := sub (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy))
  have by' := Nat.lt_succ_of_le (bound y my)
  obtain ⟨ny,hny,ey⟩ := progression 429 32 (by decide) (by decide) by'
    (odd5 five).2.2 (odd5 five).2.1
  have ty : ∀ i ∈ List.range 32, possible r11 (429+858*i) → 429+858*i = 22737 := by
    decide +kernel
  change y = 429+858*ny at ey
  have yy := ty ny hny
  rw [← ey] at yy
  exact ⟨hm,yy eleven ▸ my,x,mx,u.1⟩

#print axioms rigidity18
#print axioms rigidity19
end ModularCovers.TestBound.Endpoints
