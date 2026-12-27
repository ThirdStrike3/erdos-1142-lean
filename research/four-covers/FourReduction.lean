import FourFast

namespace ModularCovers.Four

/-- Outside the resultant pool at most one entry of J can be hit. -/
private theorem unique_hit {b p : Nat} (hp : p.Prime) (out : p ∉ pool)
    {l : List Nat} (pairs : l.Pairwise (Joint pool)) {i j : Nat}
    (hi : i ∈ l) (hj : j ∈ l) (a : Hit b p i) (c : Hit b p j) : i = j := by
  induction l with
  | nil => simp at hi
  | cons t l ih =>
    obtain ⟨h,tail⟩ := List.pairwise_cons.mp pairs
    rcases List.mem_cons.mp hi with rfl|hin <;> rcases List.mem_cons.mp hj with rfl|hjn
    · rfl
    · exact (out (h j hjn hp a c)).elim
    · exact (out (h i hin hp c a)).elim
    · exact ih tail hin hjn

private theorem residue {p b : Nat} (hp : p.Prime) (ok : checked p) :
    ∃ r ∈ menu, represents b p K r := by
  have lt := Nat.mod_lt b hp.pos
  have h := List.all_eq_true.mp ok (b%p/256) (List.mem_range.mpr (by omega))
  apply of_quick
  apply List.all_eq_true.mp h
  exact List.mem_range'.mpr ⟨b%p%256, by omega, by omega⟩

private theorem row_for
    (all_checked : ∀ p ∈ pool, p ∉ core → checked p = true)
    (shortRows : ∀ i ∈ J, ∃ r ∈ menu, r.1 = 0 ∧ ∀ j ∈ K, j ∉ J ∨ j = i → r.2.testBit j = true)
    {p b : Nat} (hp : p.Prime) (hc : p ∉ core) :
    ∃ r ∈ menu, represents b p K r := by
  by_cases h : p ∈ pool
  · exact residue hp (all_checked p h hc)
  have pick : ∃ i ∈ J, ∀ j ∈ J, Hit b p j → j = i := by
    by_cases u : ∃ i ∈ J, Hit b p i
    · obtain ⟨i,hi,hit⟩ := u
      exact ⟨i,hi,fun _ hj a => unique_hit hp h poolJoint hj hi a hit⟩
    · exact ⟨3,by decide,fun j hj a => (u ⟨j,hj,a⟩).elim⟩
  obtain ⟨i,hi,uni⟩ := pick
  obtain ⟨r,hr,hr0,hs⟩ := shortRows i hi
  refine ⟨r,hr,.inl hr0,fun j hj hit => hs j hj ?_⟩
  by_cases hJ : j ∈ J
  · exact .inr (uni j hJ hit)
  · exact .inl hJ

/-- A tag is zero (anonymous) or the actual prime. Two distinct primes
cannot claim the same nonzero tag. -/
private theorem no_clash {b p q : Nat} {x y : Row}
    (hx : represents b p K x) (hy : represents b q K y) (h : p ≠ q) :
    clash x y = false := by
  have := hx.1
  have h' := hy.1
  simp [clash]
  omega

private theorem triple {b p q r : Nat} {x y z : Row}
    (hx : represents b p K x) (hy : represents b q K y) (hz : represents b r K z)
    (pq : p ≠ q) (qr : q ≠ r) (pr : p ≠ r)
    (check : misses (bits K) x y z)
    (cover : ∀ j ∈ K, Hit b p j ∨ Hit b q j ∨ Hit b r j) :
    13 ∈ [p,q,r] ∧ 41 ∈ [p,q,r] := by
  have eq : bits K &&& (x.2 ||| y.2 ||| z.2) = bits K := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_or]
    cases e : (bits K).testBit j with
    | false => rfl
    | true =>
      have hj := (bits_spec K j).mp e
      rcases cover j hj with a|a|a
      · simp [hx.2 j hj a]
      · simp [hy.2 j hj a]
      · simp [hz.2 j hj a]
  simp [misses, eq, no_clash hx hy pq, no_clash hy hz qr, no_clash hx hz pr] at check
  have h1 := hx.1
  have h2 := hy.1
  have h3 := hz.1
  simp
  omega

private theorem not_two {b : Nat} (h : Hit b 2 2) : False := by
  obtain ⟨k,hk,hl,e⟩ := h
  have : k = 1 := by omega
  subst k
  have hm : b%2 ≡ b [MOD 2] := Nat.mod_modEq ..
  have eq := ((hm.pow 2).add_right 1).trans (e.trans (hm.pow 1).symm)
  have lt := Nat.mod_lt b (by decide : 0 < 2)
  change ((b%2)^2+1)%2 = (b%2)^1%2 at eq
  rcases (show b%2 = 0 ∨ b%2 = 1 by omega) with h|h <;> rw [h] at eq <;> contradiction

/-- The prime at exponent 2 cannot witness any exponent in K.
The remaining three must therefore include both exceptional primes. -/
theorem reduce_four
    (all_checked : ∀ p ∈ pool, p ∉ core → checked p = true)
    (shortRows : ∀ i ∈ J, ∃ r ∈ menu, r.1 = 0 ∧ ∀ j ∈ K, j ∉ J ∨ j = i → r.2.testBit j = true)
    (noTriple : menu.all (fun x => menu.all (fun y => menu.all (misses (bits K) x y))))
    {b : Nat} {ps : List Nat} (len : ps.length = 4) (nd : ps.Nodup)
    (prime : ∀ p ∈ ps, Nat.Prime p) (cover : Covers b ps)
    (avoid : ∀ p ∈ ps, p ∉ core) : 13 ∈ ps ∧ 41 ∈ ps := by
  obtain ⟨a,ha,k,hk,hl,he,_⟩ := cover 2 (by decide)
  have hit : Hit b a 2 := ⟨k,hk,hl,he⟩
  have miss (j : Nat) (hj : j ∈ K) (h : Hit b a j) : False := by
    have sm := smallJoint j hj (prime a ha) hit h
    have hc := avoid a ha
    simp [small] at sm
    simp [core] at hc
    exact not_two (show Hit b 2 2 from (show a = 2 by omega) ▸ hit)
  have l := List.length_erase_of_mem ha
  rw [len] at l
  obtain ⟨p,q,r,hps⟩ : ∃ p q r, ps.erase a = [p,q,r] := by
    generalize ps.erase a = t at *
    match t with
    | [p,q,r] => exact ⟨p,q,r,rfl⟩
    | [] | [_] | [_,_] | _::_::_::_::_ => simp at l
  have sub : ∀ t ∈ [p,q,r], t ∈ ps := by
    rw [← hps]
    exact fun _ h => List.mem_of_mem_erase h
  have d := nd.erase a
  rw [hps] at d
  simp at d
  have get (t : Nat) (ht : t ∈ [p,q,r]) :=
    row_for (b := b) all_checked shortRows (prime t (sub t ht)) (avoid t (sub t ht))
  obtain ⟨x,hx,rx⟩ := get p (by simp)
  obtain ⟨y,hy,ry⟩ := get q (by simp)
  obtain ⟨z,hz,rz⟩ := get r (by simp)
  have check := List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp noTriple x hx) y hy) z hz
  have both := triple rx ry rz d.1.1 d.2 d.1.2 check
  suffices h : ∀ j ∈ K, Hit b p j ∨ Hit b q j ∨ Hit b r j from
    ⟨sub 13 (both h).1, sub 41 (both h).2⟩
  intro j hj
  have low : ∀ j ∈ K, 2 ≤ j := by decide
  obtain ⟨t,ht,i,hi,hij,hm,_⟩ := cover j (low j hj)
  have hh : Hit b t j := ⟨i,hi,hij,hm⟩
  have ne : t ≠ a := by rintro rfl; exact miss j hj hh
  have mem := (List.mem_erase_of_ne ne).mpr ht
  rw [hps] at mem
  simp at mem
  rcases mem with rfl|rfl|rfl <;> simp [hh]

end ModularCovers.Four
