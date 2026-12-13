import CoverWithout57Rows
import CoverWithout57Roots
import CoverSevenAnchorRoots
import CoverSevenReject
import CoverFiveGenuine
import CoverThreeAnchors

namespace ModularCovers

set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

private def withoutOK (u v : Nat × Nat) (c : Nat) : Bool :=
  decide (u.1 = v.1) ||
  ([2,11,13,15].any fun j =>
    !(checkSevenResidues c 3 j || checkSevenResidues u.2 u.1 j || checkSevenResidues v.2 v.1 j)) ||
  without57Rows.any fun (p,q,m,s) =>
    decide (((p = u.1 ∧ q = v.1) ∨ (p = v.1 ∧ q = u.1)) ∧
      m = 3*u.1*v.1 ∧ s < m ∧ s%3 = c ∧ s%u.1 = u.2 ∧ s%v.1 = v.2)

private def withoutTables (xs ys : List (Nat × Nat)) : Bool :=
  xs.all fun u => ys.all fun v => (withoutOK u v 0 && withoutOK u v 1) && withoutOK u v 2

private theorem withoutA : withoutTables sevenRoots_3_7 sevenRoots_5_9 = true := by decide +kernel
private theorem withoutB : withoutTables sevenRoots_3_9 sevenRoots_5_7 = true := by decide +kernel

private theorem without_checked {b p q : Nat} (hc : Covers b [3,p,q])
    (hp : p.Prime) (hq : q.Prime) (hp3 : p ≠ 3) (hq3 : q ≠ 3) (hne : p ≠ q)
    (h : withoutOK (p,b%p) (q,b%q) (b%3) = true) :
    ∃ m, (p,q,m,b%m) ∈ without57Rows ∨ (q,p,m,b%m) ∈ without57Rows := by
  simp only [withoutOK, Bool.or_eq_true_iff, decide_eq_true_eq] at h
  rcases h with (he | reject) | finite
  · exact (hne he).elim
  · obtain ⟨j,hj,hm⟩ := List.any_eq_true.mp reject
    have lo : 2 ≤ j := by simp at hj; omega
    obtain ⟨d,hd,k,hw⟩ := hc j lo
    change ProperWitness b d j k at hw
    change (!(checkSevenResidues (b%3) 3 j || checkSevenResidues (b%p) p j ||
      checkSevenResidues (b%q) q j)) = true at hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl | rfl | rfl <;> simp [checkSevenResidues_of_proper hw] at hm
  · obtain ⟨⟨p',q',m,s⟩, hrow, htest⟩ := List.any_eq_true.mp finite
    simp only [decide_eq_true_eq] at htest
    obtain ⟨ord, hm, hs, h3s, hps, hqs⟩ := htest
    have cop3p : Nat.Coprime 3 p := (Nat.coprime_primes (by decide) hp).mpr (Ne.symm hp3)
    have cop3q : Nat.Coprime 3 q := (Nat.coprime_primes (by decide) hq).mpr (Ne.symm hq3)
    have coppq : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hne
    have e : s ≡ b [MOD m] := by
      rw [hm]
      exact (Nat.modEq_and_modEq_iff_modEq_mul (cop3q.mul_left coppq)).mp
        ⟨(Nat.modEq_and_modEq_iff_modEq_mul cop3p).mp ⟨h3s,hps⟩,hqs⟩
    have eb : b%m = s := by
      have e' : s%m = b%m := e
      rwa [Nat.mod_eq_of_lt hs, eq_comm] at e'
    refine ⟨m, ?_⟩
    rcases ord with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact Or.inl (by simpa [eb] using hrow)
    · exact Or.inr (by simpa [eb] using hrow)

private theorem odd_anchor {b p q j : Nat} (hc : Covers b [3,p,q]) (hj : j ∈ [3,5,7,9]) :
    (∃ k, ProperWitness b p j k) ∨ (∃ k, ProperWitness b q j k) := by
  have lo : 2 ≤ j := by simp at hj; omega
  have hi : j < 10 := by simp at hj; omega
  obtain ⟨d,hd,k,hw⟩ := hc j lo
  change ProperWitness b d j k at hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl
  · have tab : ∀ (a : Fin 3) (r : Fin 10), r.val ∈ [3,5,7,9] →
        check a.val [3] r.val = false := by decide +kernel
    have h := tab ⟨b%3, Nat.mod_lt _ (by decide)⟩ ⟨j,hi⟩ hj
    change check (b%3) [3] j = false at h
    rw [check_residue_of_properWitness hw] at h
    contradiction
  · exact Or.inl ⟨k,hw⟩
  · exact Or.inr ⟨k,hw⟩

private theorem no_shared35 {b p k l : Nat} (hp : p.Prime) (hp5 : p ≠ 5)
    (w3 : ProperWitness b p 3 k) (w5 : ProperWitness b p 5 l) : False := by
  rcases shared35 b p w3.1 w3.2.1 w5.1 w5.2.1
    (dvd_difference_of_properWitness w3) (dvd_difference_of_properWitness w5) with h | h | h
  · exact hp.not_dvd_one (by exact_mod_cast h)
  · have he : p = 2 := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp (by exact_mod_cast h)
    subst p
    exact not_mod_two (by decide) w3.1 w3.2.2.1
  · exact hp5 ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp (by exact_mod_cast h))

private theorem without_oriented {b p q k l : Nat} (hc : Covers b [3,p,q])
    (hp : p.Prime) (hq : q.Prime) (hp3 : p ≠ 3) (hq3 : q ≠ 3)
    (hp5 : p ≠ 5) (hq5 : q ≠ 5) (hp7 : p ≠ 7) (hq7 : q ≠ 7) (hne : p ≠ q)
    (w3 : ProperWitness b p 3 k) (w5 : ProperWitness b q 5 l) :
    ∃ m, (p,q,m,b%m) ∈ without57Rows ∨ (q,p,m,b%m) ∈ without57Rows := by
  let u := (p,b%p)
  let v := (q,b%q)
  have both : ((withoutOK u v 0 && withoutOK u v 1) && withoutOK u v 2) = true := by
    rcases odd_anchor hc (j := 7) (by decide) with ⟨_,w7⟩ | ⟨_,w7⟩
    · have a := mem_sevenRoots_3_7 hp hp5 hp7 w3 w7
      rcases odd_anchor hc (j := 9) (by decide) with ⟨_,w9⟩ | ⟨_,w9⟩
      · have b' := mem_sevenRoots_3_9 hp hp5 hp7 w3 w9
        simp [sevenRoots_3_7,sevenRoots_3_9] at a b'
        omega
      · exact List.all_eq_true.mp (List.all_eq_true.mp withoutA u a) v
          (mem_sevenRoots_5_9 hq hq5 hq7 w5 w9)
    · have a := mem_sevenRoots_5_7 hq hq5 hq7 w5 w7
      rcases odd_anchor hc (j := 9) (by decide) with ⟨_,w9⟩ | ⟨_,w9⟩
      · exact List.all_eq_true.mp (List.all_eq_true.mp withoutB u
          (mem_sevenRoots_3_9 hp hp5 hp7 w3 w9)) v a
      · have b' := mem_sevenRoots_5_9 hq hq5 hq7 w5 w9
        simp [sevenRoots_5_7,sevenRoots_5_9] at a b'
        omega
  apply without_checked hc hp hq hp3 hq3 hne
  have lo : b%3 < 3 := Nat.mod_lt _ (by decide)
  have cs : b%3 = 0 ∨ b%3 = 1 ∨ b%3 = 2 := by omega
  have h0 := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp both).1).1
  have h1 := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp both).1).2
  have h2 := (Bool.and_eq_true_iff.mp both).2
  rcases cs with h | h | h <;> rw [h]
  · exact h0
  · exact h1
  · exact h2

private theorem covers_three_without57_iff {b p q : Nat}
    (hp : p.Prime) (hq : q.Prime) (hp3 : p ≠ 3) (hq3 : q ≠ 3)
    (hp5 : p ≠ 5) (hq5 : q ≠ 5) (hp7 : p ≠ 7) (hq7 : q ≠ 7) (hne : p ≠ q) :
    Covers b [3,p,q] ↔
      ∃ m, (p,q,m,b%m) ∈ without57Rows ∨ (q,p,m,b%m) ∈ without57Rows := by
  have swap : Covers b [3,p,q] ↔ Covers b [3,q,p] := by
    constructor <;> apply covers_mono <;> simp
  constructor
  · intro hc
    rcases odd_anchor hc (j := 3) (by decide) with ⟨_,w3⟩ | ⟨_,w3⟩
    · rcases odd_anchor hc (j := 5) (by decide) with ⟨_,w5⟩ | ⟨_,w5⟩
      · exact (no_shared35 hp hp5 w3 w5).elim
      · exact without_oriented hc hp hq hp3 hq3 hp5 hq5 hp7 hq7 hne w3 w5
    · rcases odd_anchor hc (j := 5) (by decide) with ⟨_,w5⟩ | ⟨_,w5⟩
      · obtain ⟨m, h⟩ := without_oriented (swap.mp hc) hq hp hq3 hp3 hq5 hp5 hq7 hp7
          (Ne.symm hne) w3 w5
        exact ⟨m,h.elim Or.inr Or.inl⟩
      · exact (no_shared35 hq hq5 w3 w5).elim
  · rintro ⟨m,h | h⟩
    · exact covers_of_without57Rows h
    · exact swap.mpr (covers_of_without57Rows h)

/-- Complete classification of distinct, ordered prime triples avoiding both 5 and 7. -/
theorem covers_without57_iff {b p q r : Nat}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p < q) (hqr : q < r)
    (hp5 : p ≠ 5) (hq5 : q ≠ 5) (hr5 : r ≠ 5)
    (hp7 : p ≠ 7) (hq7 : q ≠ 7) (hr7 : r ≠ 7) :
    Covers b [p,q,r] ↔ p = 3 ∧ ∃ m, (q,r,m,b%m) ∈ without57Rows := by
  constructor
  · intro hc
    have not2 : p ≠ 2 := by
      intro e
      subst p
      have := pair_primes hq hr (drop_two hc)
      omega
    have three := triple_meets_357 hp hq hr hpq hqr hc
    simp only [List.mem_cons,List.not_mem_nil,or_false,hp5,hq5,hr5,hp7,hq7,hr7] at three
    have eq3 : p = 3 := by
      have := hp.two_le
      omega
    subst p
    have h := (covers_three_without57_iff hq hr (by omega) (by omega)
      hq5 hr5 hq7 hr7 (ne_of_lt hqr)).mp hc
    obtain ⟨m, row | row⟩ := h
    · exact ⟨rfl,m,row⟩
    · simp [without57Rows] at row
      omega
  · rintro ⟨rfl,m,row⟩
    exact covers_of_without57Rows row

theorem without57_row_no_pair_iff {b p q m : Nat}
    (row : (p,q,m,b%m) ∈ without57Rows) :
    NoPairCover b ↔ b%5 ∈ [0,1,4] := by
  have table : without57Rows.all (fun (_,_,m,a) =>
      decide (3 ∣ m ∧ a%3 = 2 ∧ 5 ≤ a)) = true := by decide +kernel
  have ht := List.all_eq_true.mp table _ row
  have facts : 3 ∣ m ∧ (b%m)%3 = 2 ∧ 5 ≤ b%m := of_decide_eq_true ht
  have h3 : b%3 = 2 := by simpa [Nat.mod_mod_of_dvd _ facts.1] using facts.2.1
  have hb : 5 ≤ b := facts.2.2.trans (Nat.mod_le b m)
  constructor
  · intro hn
    have hm := Nat.mod_lt b (by decide : 0 < 5)
    by_contra h
    have h5 : b%5 = 2 ∨ b%5 = 3 := by simp at h; omega
    have tab : ∀ a : Fin 15, (a.val%5 = 2 ∨ a.val%5 = 3) →
        a.val%3 = 2 → a.val ∈ [2,8] := by decide +kernel
    apply hn 3 5 (by decide) (by decide)
    apply (pair35 b (by omega)).mpr
    exact ⟨by omega, tab ⟨b%15, Nat.mod_lt _ (by decide)⟩
      (by simpa [Nat.mod_mod_of_dvd _ (by decide : 5 ∣ 15)] using h5)
      (by simpa [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 15)] using h3)⟩
  · intro h5 p q hp hq hc
    have h := two_base (by omega : 2 ≤ b) hp hq hc
    rcases h with h | h
    · have h' := Nat.mod_mod_of_dvd b (by decide : 5 ∣ 15)
      simp [Base35] at h
      rcases h with h | h <;> rw [h] at h' <;> simp at h' <;> simp [← h'] at h5
    · have h' := Nat.mod_mod_of_dvd b (by decide : 5 ∣ 35)
      simp [Base57] at h
      rcases h with h | h | h | h <;> rw [h] at h' <;> simp at h' <;> simp [← h'] at h5

#print axioms covers_without57_iff
#print axioms without57_row_no_pair_iff

end ModularCovers
