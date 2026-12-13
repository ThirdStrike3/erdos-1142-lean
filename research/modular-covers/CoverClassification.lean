import CoverBezout

namespace ModularCovers

theorem swap_pair {b p q : Nat} (h : Covers b [p,q]) : Covers b [q,p] := by
  intro j hj
  obtain ⟨r,hr,k,hk,hkj,he,hl,hu⟩ := h j hj
  exact ⟨r,by simpa [List.mem_cons, or_comm] using hr,k,hk,hkj,he,hl,hu⟩

theorem not_mod_two {b j k : Nat} (hj : 0 < j) (hk : 0 < k) :
    (b^j + 1) % 2 ≠ b^k % 2 := by
  intro he
  have hm : b % 2 ≡ b [MOD 2] := Nat.mod_modEq ..
  have ha := (hm.pow j).add_right 1
  have hc := hm.pow k
  have hr : b%2 = 0 ∨ b%2 = 1 := by omega
  change ((b%2)^j + 1)%2 = (b^j+1)%2 at ha
  change ((b%2)^k)%2 = b^k%2 at hc
  rcases hr with hr | hr
  · simp [hr, zero_pow (by omega : j ≠ 0), zero_pow (by omega : k ≠ 0)] at ha hc
    omega
  · simp [hr] at ha hc
    omega

private def At (b p j : Nat) : Prop :=
  ∃ k, 0 < k ∧ k < j ∧ (p : Int) ∣ difference (b : Int) j k

private theorem int_difference_iff (b p j k : Nat) :
    (p : Int) ∣ difference (b : Int) j k ↔ (b^j+1)%p = b^k%p := by
  have h := (Nat.modEq_iff_dvd (a := b^k) (b := b^j+1) (n := p))
  rw [← eq_comm]
  unfold difference
  convert h.symm using 1; grind

private theorem at_of_cover {b ps} (h : Covers b ps) {j} (hj : 2 ≤ j) :
    ∃ p ∈ ps, At b p j := by
  obtain ⟨p,hp,k,hk,hkj,he,_,_⟩ := h j hj
  exact ⟨p,hp,k,hk,hkj,(int_difference_iff b p j k).mpr he⟩

private theorem at_pair {b p q j} (h : Covers b [p,q]) (hj : 2 ≤ j) :
    At b p j ∨ At b q j := by
  obtain ⟨r,hr,hh⟩ := at_of_cover h hj
  simp at hr
  rcases hr with rfl | rfl
  · exact Or.inl hh
  · exact Or.inr hh

private theorem not_dvd_one {p : Nat} (hp : 1 < p) (h : (p : Int) ∣ (1 : Int)) :
    False := by
  have n : p ∣ 1 := Int.natCast_dvd_natCast.mp (by simpa using h)
  have := Nat.le_of_dvd (by decide : 0 < 1) n
  omega

private theorem eq_of_int_dvd_prime {p n : Nat} (hp : 1 < p)
    (hn : n.Prime) (hd : (p : Int) ∣ (n : Int)) : p = n := by
  rcases (Nat.dvd_prime hn).mp (Int.natCast_dvd_natCast.mp hd) with he | he
  · omega
  · exact he

theorem no_singleton {b p} (hp : 1 < p) : ¬ Covers b [p] := by
  intro h
  obtain ⟨p₀,h₀,k,hk,hkj,hd⟩ := at_of_cover h (j := 2) (by decide)
  obtain ⟨p₁,h₁,l,hl,hlj,he⟩ := at_of_cover h (j := 3) (by decide)
  simp only [List.mem_singleton] at h₀ h₁
  subst p₀
  subst p₁
  exact not_dvd_one hp (shared23 b p hk hkj hl hlj hd he)

private theorem ordered_primes {b p q} (hp : p.Prime) (hq : q.Prime)
    (hnep : p ≠ 2) (hneq : q ≠ 2) (h : Covers b [p,q]) (h2 : At b p 2) :
    q = 5 ∧ (p = 3 ∨ p = 7) := by
  have hp' : 1 < p := hp.two_le
  have hq' : 1 < q := hq.two_le
  obtain ⟨k,hk,hkj,hd⟩ := h2
  have h3 : At b q 3 := (at_pair h (j := 3) (by decide)).resolve_left (by
    rintro ⟨l,hl,hlj,he⟩
    exact not_dvd_one hp' (shared23 b p hk hkj hl hlj hd he))
  obtain ⟨i,hi,hij,hf⟩ := h3
  by_cases e : p = 3
  · have h5 : At b q 5 := (at_pair h (j := 5) (by decide)).resolve_left (by
      rintro ⟨l,hl,hlj,he⟩
      rcases shared25 b p hk hkj hl hlj hd he with d | d
      · exact hnep (eq_of_int_dvd_prime hp' (by decide : Nat.Prime 2) d)
      · have := eq_of_int_dvd_prime hp' (by decide : Nat.Prime 7) d
        omega)
    obtain ⟨l,hl,hlj,he⟩ := h5
    rcases shared35 b q hi hij hl hlj hf he with d | d | d
    · exact (not_dvd_one hq' d).elim
    · exact (hneq (eq_of_int_dvd_prime hq' (by decide : Nat.Prime 2) d)).elim
    · exact ⟨eq_of_int_dvd_prime hq' (by decide : Nat.Prime 5) d, Or.inl e⟩
  · have h4 : At b q 4 := (at_pair h (j := 4) (by decide)).resolve_left (by
      rintro ⟨l,hl,hlj,he⟩
      rcases shared24 b p hk hkj hl hlj hd he with d | d
      · exact hnep (eq_of_int_dvd_prime hp' (by decide : Nat.Prime 2) d)
      · exact e (eq_of_int_dvd_prime hp' (by decide : Nat.Prime 3) d))
    obtain ⟨l,hl,hlj,he⟩ := h4
    have qe : q = 5 := by
      rcases shared34 b q hi hij hl hlj hf he with d | d
      · exact (not_dvd_one hq' d).elim
      · exact eq_of_int_dvd_prime hq' (by decide : Nat.Prime 5) d
    subst q
    have h5 : b % 5 = 2 ∨ b % 5 = 3 := by
      have ok : ∀ r : Fin 5, check r.val [5] 3 = true → r.val = 2 ∨ r.val = 3 := by decide +kernel
      have pass : check (b % 5) [5] 3 = true := by
        have ri := (int_difference_iff b 5 3 i).mp hf
        have hm : b%5 ≡ b [MOD 5] := Nat.mod_modEq ..
        exact check_iff.mpr ⟨5,by simp,i,hi,hij,
          ((hm.pow 3).add_right 1).trans (ri.trans (hm.pow i).symm)⟩
      exact ok ⟨b%5, Nat.mod_lt _ (by decide)⟩ pass
    have h6 : At b p 6 := (at_pair h (j := 6) (by decide)).resolve_right (by
      rintro ⟨l,hl,hlj,he⟩
      have hm : b%5 ≡ b [MOD 5] := Nat.mod_modEq ..
      have hz := (int_difference_iff b 5 6 l).mp he
      have clash := ((hm.pow 6).add_right 1).trans (hz.trans (hm.pow l).symm)
      have bad : ∀ r : Fin 5, r.val = 2 ∨ r.val = 3 →
          ∀ l : Fin 6, 0 < l.val → (r.val^6+1)%5 ≠ r.val^l.val%5 := by decide +kernel
      exact bad ⟨b%5,Nat.mod_lt _ (by decide)⟩ h5 ⟨l,hlj⟩ hl clash)
    obtain ⟨l,hl,hlj,he⟩ := h6
    rcases shared26 b p hk hkj hl hlj hd he with d | d
    · exact (e (eq_of_int_dvd_prime hp' (by decide : Nat.Prime 3) d)).elim
    · exact ⟨rfl,Or.inr (eq_of_int_dvd_prime hp' (by decide : Nat.Prime 7) d)⟩

theorem pair_primes {b p q} (hp : p.Prime) (hq : q.Prime) (h : Covers b [p,q]) :
    (p = 3 ∧ q = 5) ∨ (p = 5 ∧ q = 3) ∨ (p = 5 ∧ q = 7) ∨ (p = 7 ∧ q = 5) := by
  have np : p ≠ 2 := by
    intro e
    subst p
    apply no_singleton hq.two_le
    intro j hj
    obtain ⟨r,hr,k,hk,hkj,he,hpos,hlt⟩ := h j hj
    simp at hr
    rcases hr with rfl | rfl
    · exact (not_mod_two (by omega : 0 < j) hk he).elim
    · exact ⟨r,by simp,k,hk,hkj,he,hpos,hlt⟩
  have nq : q ≠ 2 := by
    intro e
    subst q
    apply no_singleton hp.two_le
    intro j hj
    obtain ⟨r,hr,k,hk,hkj,he,hpos,hlt⟩ := h j hj
    simp at hr
    rcases hr with rfl | rfl
    · exact ⟨r,by simp,k,hk,hkj,he,hpos,hlt⟩
    · exact (not_mod_two (by omega : 0 < j) hk he).elim
  rcases at_pair h (j := 2) (by decide) with a | a
  · obtain ⟨e,f⟩ := ordered_primes hp hq np nq h a
    omega
  · obtain ⟨e,f⟩ := ordered_primes hq hp nq np (swap_pair h) a
    omega


#print axioms pair_primes
#print axioms no_singleton
end ModularCovers
