import CoverSevenReject
import CoverSevenAnchorRoots
import CoverSevenFinite
import CoverSevenSplit

namespace ModularCovers

private def rejectMixed (js : List Nat) (u v : Nat × Nat) (c : Nat) : Bool :=
  js.any fun j =>
    !(checkSevenResidues c 7 j || checkSevenResidues u.2 u.1 j || checkSevenResidues v.2 v.1 j)

private def matchesFinite (u v : Nat × Nat) (c : Nat) : Bool :=
  sevenFiniteRows.any fun (p,q,m,s) =>
    decide (((p = u.1 ∧ q = v.1) ∨ (p = v.1 ∧ q = u.1)) ∧
      m = 7*u.1*v.1 ∧ s < m ∧ s%7 = c ∧ s%u.1 = u.2 ∧ s%v.1 = v.2)

def mixedOK (js : List Nat) (u v : Nat × Nat) (c : Nat) : Bool :=
  decide (u.1 = v.1 ∨ (v.1 = 13 ∧ v.2 ∈ [2,6,7,11])) ||
    rejectMixed js u v c || matchesFinite u v c

def tablesOK (js : List Nat) (xs ys : List (Nat × Nat)) : Bool :=
  xs.all fun u => ys.all fun v => mixedOK js u v 3 && mixedOK js u v 5

private def mixedExps := [21,27,33,39,45,51,99]

private theorem mixedA : tablesOK mixedExps sevenRoots_3_9 sevenRoots_4_15 = true := by decide +kernel
private theorem mixedB : tablesOK mixedExps sevenRoots_3_15 sevenRoots_4_9 = true := by decide +kernel

private theorem check_from_cover {b p q j : Nat} (hc : Covers b [7,p,q]) (hj : 2 ≤ j) :
    (checkSevenResidues (b%7) 7 j || checkSevenResidues (b%p) p j || checkSevenResidues (b%q) q j) = true := by
  obtain ⟨d,hd,k,hw⟩ := hc j hj
  change ProperWitness b d j k at hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl
  · simp [checkSevenResidues_of_proper hw]
  · simp [checkSevenResidues_of_proper hw]
  · simp [checkSevenResidues_of_proper hw]

theorem seven_classification_of_checked {b p q : Nat} {js : List Nat} (hc : Covers b [7,p,q])
    (h7 : b%7 = 3 ∨ b%7 = 5)
    (hp : p.Prime) (hq : q.Prime) (hp7 : p ≠ 7) (hq7 : q ≠ 7) (hne : p ≠ q)
    (hjs : ∀ j ∈ js, 2 ≤ j)
    (both : (mixedOK js (p,b%p) (q,b%q) 3 && mixedOK js (p,b%p) (q,b%q) 5) = true) :
    (q = 13 ∧ b%13 ∈ [2,6,7,11]) ∨
      ∃ m, (p,q,m,b%m) ∈ sevenFiniteRows ∨ (q,p,m,b%m) ∈ sevenFiniteRows := by
  let u := (p,b%p)
  let v := (q,b%q)
  have ok : mixedOK js u v (b%7) = true := by
    rcases h7 with h | h
    · simpa [h] using (Bool.and_eq_true_iff.mp both).1
    · simpa [h] using (Bool.and_eq_true_iff.mp both).2
  have cases : (p = q ∨ (q = 13 ∧ b%q ∈ [2,6,7,11])) ∨
      rejectMixed js u v (b%7) = true ∨ matchesFinite u v (b%7) = true := by
    simp only [mixedOK, Bool.or_eq_true_iff, decide_eq_true_eq, u, v] at ok
    tauto
  rcases cases with (he | ⟨he,hr⟩) | reject | finite
  · exact (hne he).elim
  · exact Or.inl ⟨he, by simpa [v,he] using hr⟩
  · obtain ⟨j,hj,hm⟩ := List.any_eq_true.mp reject
    have ht := check_from_cover hc (hjs j hj)
    change (!(checkSevenResidues (b%7) 7 j || checkSevenResidues (b%p) p j || checkSevenResidues (b%q) q j)) = true at hm
    simp [ht] at hm
  · obtain ⟨row, hrow, htest⟩ := List.any_eq_true.mp finite
    obtain ⟨p',q',m,s⟩ := row
    simp only [decide_eq_true_eq] at htest
    obtain ⟨ord, hm, hs, h7s, hps, hqs⟩ := htest
    have cop7p : Nat.Coprime 7 p :=
      (Nat.coprime_primes (by decide) hp).mpr (Ne.symm hp7)
    have cop7q : Nat.Coprime 7 q :=
      (Nat.coprime_primes (by decide) hq).mpr (Ne.symm hq7)
    have coppq : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hne
    have e : s ≡ b [MOD m] := by
      rw [hm]
      exact (Nat.modEq_and_modEq_iff_modEq_mul (cop7q.mul_left coppq)).mp
        ⟨(Nat.modEq_and_modEq_iff_modEq_mul cop7p).mp ⟨h7s,hps⟩,hqs⟩
    have eb : b%m = s := by
      have e' : s%m = b%m := e
      rwa [Nat.mod_eq_of_lt hs, eq_comm] at e'
    refine Or.inr ⟨m, ?_⟩
    rcases ord with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact Or.inl (by simpa [eb] using hrow)
    · exact Or.inr (by simpa [eb] using hrow)

theorem seven_mixed_classification {b p q : Nat} (hc : Covers b [7,p,q])
    (h7 : b%7 = 3 ∨ b%7 = 5)
    (hp : p.Prime) (hq : q.Prime) (hp7 : p ≠ 7) (hq7 : q ≠ 7) (hne : p ≠ q)
    (mixed : ((p,b%p) ∈ sevenRoots_3_9 ∧ (q,b%q) ∈ sevenRoots_4_15) ∨
      ((p,b%p) ∈ sevenRoots_3_15 ∧ (q,b%q) ∈ sevenRoots_4_9)) :
    (q = 13 ∧ b%13 ∈ [2,6,7,11]) ∨
      ∃ m, (p,q,m,b%m) ∈ sevenFiniteRows ∨ (q,p,m,b%m) ∈ sevenFiniteRows := by
  let u := (p,b%p)
  let v := (q,b%q)
  have both : (mixedOK mixedExps u v 3 && mixedOK mixedExps u v 5) = true := by
    rcases mixed with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · exact List.all_eq_true.mp (List.all_eq_true.mp mixedA u ha) v hb
    · exact List.all_eq_true.mp (List.all_eq_true.mp mixedB u ha) v hb
  apply seven_classification_of_checked hc h7 hp hq hp7 hq7 hne _ both
  intro j hj
  simp [mixedExps] at hj
  omega

#print axioms seven_mixed_classification


/-- Outside the explicitly marked cases with 23 or 47, the oriented seven
branch is either in the variable family or in the checked finite list. -/
theorem seven_classification_except_residual {b p q k l : Nat} (hc : Covers b [7,p,q])
    (hb : b%7 = 3 ∨ b%7 = 5) (hp : p.Prime) (hq : q.Prime)
    (hp5 : p ≠ 5) (hq5 : q ≠ 5) (hp7 : p ≠ 7) (hq7 : q ≠ 7) (hne : p ≠ q)
    (h3 : ProperWitness b p 3 k) (h4 : ProperWitness b q 4 l) :
    (q = 13 ∧ b%13 ∈ [2,6,7,11]) ∨
    (∃ m, (p,q,m,b%m) ∈ sevenFiniteRows ∨ (q,p,m,b%m) ∈ sevenFiniteRows) ∨
    (p = 23 ∧ b%23 ∈ [15,20]) ∨ (q = 47 ∧ b%47 ∈ [6,8]) := by
  have lift (h : (q = 13 ∧ b%13 ∈ [2,6,7,11]) ∨
      ∃ m, (p,q,m,b%m) ∈ sevenFiniteRows ∨ (q,p,m,b%m) ∈ sevenFiniteRows) :
      (q = 13 ∧ b%13 ∈ [2,6,7,11]) ∨
      (∃ m, (p,q,m,b%m) ∈ sevenFiniteRows ∨ (q,p,m,b%m) ∈ sevenFiniteRows) ∨
      (p = 23 ∧ b%23 ∈ [15,20]) ∨ (q = 47 ∧ b%47 ∈ [6,8]) :=
    h.elim Or.inl (fun h => Or.inr (Or.inl h))
  rcases anchor_for_other_prime hc hb (j := 9) (by decide) with ⟨_,w9⟩ | ⟨_,w9⟩
  · rcases anchor_for_other_prime hc hb (j := 15) (by decide) with ⟨_,w15⟩ | ⟨_,w15⟩
    · exact Or.inr (Or.inr (Or.inl (shared_3_9_15 hp hp5 hp7 h3 w9 w15)))
    · exact lift (seven_mixed_classification hc hb hp hq hp7 hq7 hne
        (Or.inl ⟨mem_sevenRoots_3_9 hp hp5 hp7 h3 w9, mem_sevenRoots_4_15 hq hq5 hq7 h4 w15⟩))
  · rcases anchor_for_other_prime hc hb (j := 15) (by decide) with ⟨_,w15⟩ | ⟨_,w15⟩
    · exact lift (seven_mixed_classification hc hb hp hq hp7 hq7 hne
        (Or.inr ⟨mem_sevenRoots_3_15 hp hp5 hp7 h3 w15, mem_sevenRoots_4_9 hq hq5 hq7 h4 w9⟩))
    · exact (shared_4_9_15 hq hq5 h4 w9 w15).elim Or.inl (fun h => Or.inr (Or.inr (Or.inr h)))

theorem genuine_seven_without_five_except_residual {b p q : Nat}
    (hp : p.Prime) (hq : q.Prime) (hp5 : p ≠ 5) (hq5 : q ≠ 5)
    (hp7 : p ≠ 7) (hq7 : q ≠ 7) (hn : NoPairCover b) (hc : Covers b [7,p,q]) :
    (b%7 = 3 ∨ b%7 = 5) ∧
    (((p = 13 ∨ q = 13) ∧ b%13 ∈ [2,6,7,11]) ∨
      (∃ m, (p,q,m,b%m) ∈ sevenFiniteRows ∨ (q,p,m,b%m) ∈ sevenFiniteRows) ∨
      ((p = 23 ∨ q = 23) ∧ b%23 ∈ [15,20]) ∨
      ((p = 47 ∨ q = 47) ∧ b%47 ∈ [6,8])) := by
  have h7 := genuine_seven_without_five_residue hp hq hp5 hq5 hp7 hq7 hn hc
  have hne : p ≠ q := by
    intro he
    subst q
    exact hn 7 p (by decide) hp (covers_mono (by simp) hc)
  refine ⟨h7, ?_⟩
  rcases seven_anchors_separate hc h7 hp hq hp5 hq5 with ⟨_,_,w3,w4⟩ | ⟨_,_,w3,w4⟩
  · have h := seven_classification_except_residual hc h7 hp hq hp5 hq5 hp7 hq7 hne w3 w4
    rcases h with ⟨he,hr⟩ | h | ⟨he,hr⟩ | ⟨he,hr⟩
    · exact Or.inl ⟨Or.inr he, hr⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl ⟨Or.inl he, hr⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨Or.inr he, hr⟩))
  · have hs : Covers b [7,q,p] := by
      apply covers_mono _ hc
      intro d hd
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hd ⊢
      tauto
    have h := seven_classification_except_residual hs h7 hq hp hq5 hp5 hq7 hp7
      (Ne.symm hne) w3 w4
    rcases h with ⟨he,hr⟩ | ⟨m,hm⟩ | ⟨he,hr⟩ | ⟨he,hr⟩
    · exact Or.inl ⟨Or.inl he, hr⟩
    · exact Or.inr (Or.inl ⟨m, hm.elim Or.inr Or.inl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨Or.inr he, hr⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨Or.inl he, hr⟩))

#print axioms seven_classification_except_residual
#print axioms genuine_seven_without_five_except_residual

end ModularCovers
