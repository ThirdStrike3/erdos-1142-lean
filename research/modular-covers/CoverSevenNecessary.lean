import CoverFiveGenuine
import CoverSevenJoint
import CoverShared45

namespace ModularCovers

private theorem seven_inactive {b j k : Nat} (h : b%7 ∈ [0,1,6]) :
    ¬ ProperWitness b 7 j k := by
  have table : ∀ a : Fin 7, a.val ∈ [0,1,6] →
      a.val^3 ≡ a.val [MOD 7] := by decide +kernel
  have miss : ∀ (a : Fin 7) (r s : Fin 3), a.val ∈ [0,1,6] →
      1 ≤ r.val → 1 ≤ s.val →
      (a.val^r.val+1)%7 ≠ a.val^s.val%7 := by decide +kernel
  let a : Fin 7 := ⟨b%7, Nat.mod_lt _ (by decide)⟩
  exact miss_of_positive_period (T := 2) (by decide) (table a h)
    (fun r s rlo rhi slo shi => miss a ⟨r, by omega⟩ ⟨s, by omega⟩ h rlo slo)

private theorem order_three_miss {b j k : Nat} (h : b%7 = 2 ∨ b%7 = 4)
    (hj : j ∈ [2,4,5,7,11]) : ¬ ProperWitness b 7 j k := by
  have table : ∀ (a : Fin 7) (i : Fin 12), (a.val = 2 ∨ a.val = 4) →
      i.val ∈ [2,4,5,7,11] → check a.val [7] i.val = false := by decide +kernel
  have hlt : j < 12 := by simp at hj; omega
  intro hw
  have hn := table ⟨b%7, Nat.mod_lt _ (by decide)⟩ ⟨j,hlt⟩ h hj
  have ht := check_residue_of_properWitness hw
  change check (b%7) [7] j = false at hn
  rw [ht] at hn
  contradiction

private theorem three_miss {b j k : Nat} (hj : j ∈ [5,7,11]) :
    ¬ ProperWitness b 3 j k := by
  have table : ∀ (a : Fin 3) (i : Fin 12), i.val ∈ [5,7,11] →
      check a.val [3] i.val = false := by decide +kernel
  have hlt : j < 12 := by simp at hj; omega
  intro hw
  have hn := table ⟨b%3, Nat.mod_lt _ (by decide)⟩ ⟨j,hlt⟩ hj
  have ht := check_residue_of_properWitness hw
  change check (b%3) [3] j = false at hn
  rw [ht] at hn
  contradiction

private theorem select_third {b q p j : Nat} (hc : Covers b [7,q,p]) (hj : 2 ≤ j)
    (m7 : ∀ k, ¬ ProperWitness b 7 j k) (mq : ∀ k, ¬ ProperWitness b q j k) :
    ∃ k, ProperWitness b p j k := by
  obtain ⟨d,hd,k,hw⟩ := hc j hj
  change ProperWitness b d j k at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl
  · exact (m7 k hw).elim
  · exact (mq k hw).elim
  · exact ⟨k,hw⟩

private theorem no_common_early {p d : Nat} (hp : 7 < p)
    (hd : d ≤ 7) (hpos : 0 < d) (h : (p : Int) ∣ (d : Int)) : False := by
  have h' : p ∣ d := by exact_mod_cast h
  have := Nat.le_of_dvd hpos h'
  omega

private theorem large_prime_misses_4 {b q k l : Nat} (hq : 7 < q)
    (ht : ProperWitness b q 2 k) : ¬ ProperWitness b q 4 l := by
  intro hw
  rcases shared24 b q ht.1 ht.2.1 hw.1 hw.2.1
      (dvd_difference_of_properWitness ht) (dvd_difference_of_properWitness hw) with h | h
  · exact no_common_early hq (d := 2) (by decide) (by decide) h
  · exact no_common_early hq (d := 3) (by decide) (by decide) h

private theorem large_prime_misses_5 {b q k l : Nat} (hq : 7 < q)
    (ht : ProperWitness b q 2 k) : ¬ ProperWitness b q 5 l := by
  intro hw
  have hs := shared25 b q ht.1 ht.2.1 hw.1 hw.2.1
      (dvd_difference_of_properWitness ht) (dvd_difference_of_properWitness hw)
  rcases hs with h | h
  · exact no_common_early hq (d := 2) (by decide) (by decide) h
  · exact no_common_early hq (d := 7) (by decide) (by decide) h

private theorem cannot_share_45_11 {b p k l m : Nat} (hp : p.Prime) (hp5 : p ≠ 5)
    (h4 : ProperWitness b p 4 k) (h5 : ProperWitness b p 5 l)
    (h11 : ProperWitness b p 11 m) : False := by
  have hs := shared45 b p h4.1 h4.2.1 h5.1 h5.2.1
    (dvd_difference_of_properWitness h4) (dvd_difference_of_properWitness h5)
  rcases hs with h | h | h | h
  · exact hp.not_dvd_one (by exact_mod_cast h)
  · have he : p = 2 := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp (by exact_mod_cast h)
    subst p
    exact not_mod_two (by decide) h4.1 h4.2.2.1
  · exact hp5 ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp (by exact_mod_cast h))
  · have he : p = 17 := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp (by exact_mod_cast h)
    subst p
    have table : ∀ a : Fin 17,
        check a.val [17] 4 = true → check a.val [17] 5 = true →
        check a.val [17] 11 = false := by decide +kernel
    have hn := table ⟨b%17, Nat.mod_lt _ (by decide)⟩
      (check_residue_of_properWitness h4) (check_residue_of_properWitness h5)
    change check (b%17) [17] 11 = false at hn
    rw [check_residue_of_properWitness h11] at hn
    contradiction

private theorem cannot_share_57_11 {b p k l m : Nat} (hp : p.Prime)
    (hp5 : p ≠ 5) (hp7 : p ≠ 7)
    (h5 : ProperWitness b p 5 k) (h7 : ProperWitness b p 7 l)
    (h11 : ProperWitness b p 11 m) : False := by
  have hs := prime_of_joint_5_7 hp h5 h7
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact not_mod_two (by decide) h5.1 h5.2.2.1
  · exact three_miss (by decide) h5
  · exact hp5 rfl
  · exact hp7 rfl
  · have table : ∀ a : Fin 17,
        check a.val [17] 5 = true → check a.val [17] 7 = true →
        check a.val [17] 11 = false := by decide +kernel
    have hn := table ⟨b%17, Nat.mod_lt _ (by decide)⟩
      (check_residue_of_properWitness h5) (check_residue_of_properWitness h7)
    change check (b%17) [17] 11 = false at hn
    rw [check_residue_of_properWitness h11] at hn
    contradiction
  · have table : ∀ a : Fin 67,
        check a.val [67] 5 = true → check a.val [67] 7 = true →
        check a.val [67] 11 = false := by decide +kernel
    have hn := table ⟨b%67, Nat.mod_lt _ (by decide)⟩
      (check_residue_of_properWitness h5) (check_residue_of_properWitness h7)
    change check (b%67) [67] 11 = false at hn
    rw [check_residue_of_properWitness h11] at hn
    contradiction

private theorem rule_out_order_three {b q p k : Nat} (h : b%7 = 2 ∨ b%7 = 4)
    (hq : q.Prime) (hp : p.Prime) (hq5 : q ≠ 5) (hq7 : q ≠ 7) (hp5 : p ≠ 5) (hp7 : p ≠ 7)
    (hc : Covers b [7,q,p]) (ht : ProperWitness b q 2 k) : False := by
  by_cases hq3 : q = 3
  · subst q
    obtain ⟨_, w5⟩ := select_third hc (j := 5) (by decide)
      (fun _ => order_three_miss h (by decide)) (fun _ => three_miss (by decide))
    obtain ⟨_, w7⟩ := select_third hc (j := 7) (by decide)
      (fun _ => order_three_miss h (by decide)) (fun _ => three_miss (by decide))
    obtain ⟨_, w11⟩ := select_third hc (j := 11) (by decide)
      (fun _ => order_three_miss h (by decide)) (fun _ => three_miss (by decide))
    exact cannot_share_57_11 hp hp5 hp7 w5 w7 w11
  have qlarge : 7 < q := by
    by_contra! hle
    have table : ∀ q : Fin 8, q.val.Prime → q.val ∈ [2,3,5,7] := by decide +kernel
    have hh : q ∈ [2,3,5,7] := table ⟨q,by omega⟩ hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hh
    rcases hh with rfl | h3 | h5 | h7
    · exact not_mod_two (by decide) ht.1 ht.2.2.1
    · exact hq3 h3
    · exact hq5 h5
    · exact hq7 h7
  obtain ⟨_, w4⟩ := select_third hc (j := 4) (by decide)
    (fun _ => order_three_miss h (by decide)) (fun _ => large_prime_misses_4 qlarge ht)
  obtain ⟨_, w5⟩ := select_third hc (j := 5) (by decide)
    (fun _ => order_three_miss h (by decide)) (fun _ => large_prime_misses_5 qlarge ht)
  obtain ⟨_, w11⟩ := select_third hc (j := 11) (by decide)
    (fun _ => order_three_miss h (by decide)) (fun _ hw => by
      have hmem := prime_of_joint_2_11 hq ht hw
      simp at hmem
      omega)
  exact cannot_share_45_11 hp hp5 w4 w5 w11

theorem genuine_seven_without_five_residue {b p q : Nat}
    (hp : p.Prime) (hq : q.Prime) (hp5 : p ≠ 5) (hq5 : q ≠ 5)
    (hp7 : p ≠ 7) (hq7 : q ≠ 7) (hn : NoPairCover b) (hc : Covers b [7,p,q]) :
    b%7 = 3 ∨ b%7 = 5 := by
  have hb : b%7 < 7 := Nat.mod_lt _ (by decide)
  by_contra h
  have cases : b%7 ∈ [0,1,6] ∨ b%7 = 2 ∨ b%7 = 4 := by simp; omega
  rcases cases with hzero | hord
  · apply hn p q hp hq
    intro j hj
    obtain ⟨d,hd,k,hw⟩ := hc j hj
    change ProperWitness b d j k at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact (seven_inactive hzero hw).elim
    · exact ⟨_,by simp,k,hw⟩
    · exact ⟨_,by simp,k,hw⟩
  · obtain ⟨d,hd,k,hw⟩ := hc 2 (by decide)
    change ProperWitness b d 2 k at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact order_three_miss hord (by decide) hw
    · exact rule_out_order_three hord hp hq hp5 hp7 hq5 hq7 hc hw
    · have hc' : Covers b [7,d,p] := covers_mono (by
        intro s hs
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hs ⊢
        tauto) hc
      exact rule_out_order_three hord hq hp hq5 hq7 hp5 hp7 hc' hw

#print axioms genuine_seven_without_five_residue

end ModularCovers
