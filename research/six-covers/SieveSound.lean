import SieveRules

namespace ModularCovers.Sieve

private theorem shared {b : Nat} {ps js : List Nat}
    (size : ps.length < js.length)
    (pairs : js.Pairwise fun i j => hasPair rules i j = true)
    (hit : ∀ i ∈ js, ∃ p ∈ ps, Four.Hit b p i) :
    ∃ i ∈ js, ∃ j ∈ js, hasPair rules i j ∧ ∃ p ∈ ps, Four.Hit b p i ∧ Four.Hit b p j := by
  induction js generalizing ps with
  | nil => simp at size
  | cons i js ih =>
    obtain ⟨p,hp,a⟩ := hit i (by simp)
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp pairs
    by_cases w : ∃ j ∈ js, Four.Hit b p j
    · obtain ⟨j,hj,c⟩ := w
      exact ⟨i,by simp,j,List.mem_cons_of_mem _ hj,head j hj,p,hp,a,c⟩
    have h : ∀ j ∈ js, ∃ q ∈ ps.erase p, Four.Hit b q j := by
      intro j hj
      obtain ⟨q,hq,y⟩ := hit j (List.mem_cons_of_mem _ hj)
      have ne : q ≠ p := by rintro rfl; exact w ⟨j,hj,y⟩
      exact ⟨q,(List.mem_erase_of_ne ne).mpr hq,y⟩
    have sz : (ps.erase p).length < js.length := by
      rw [List.length_erase_of_mem hp]
      have := List.length_pos_of_mem hp
      simp only [List.length_cons] at size
      omega
    obtain ⟨u,hu,v,hv,t⟩ := ih sz tail h
    obtain ⟨key,q,hq,x,y⟩ := t
    exact ⟨u,List.mem_cons_of_mem _ hu,v,List.mem_cons_of_mem _ hv,
      key,q,List.mem_of_mem_erase hq,x,y⟩

theorem impossible {b n m : Nat} {ps used target : List Nat} {live : List (List Nat)}
    (ok : run rules codes n m used live) (mem : target ∈ live)
    (size : ps.length ≤ n) (nd : ps.Nodup)
    (prime : ∀ p ∈ ps, Nat.Prime p) (fresh : ∀ p ∈ ps, p ∉ used)
    (avoid : ∀ p ∈ ps, p ∉ target)
    (hit : ∀ i ∈ codes, m.testBit i = true → ∃ p ∈ ps, Four.Hit b p (exponent i)) :
    False := by
  induction n generalizing ps m used live with
  | zero =>
    rw [run] at ok
    obtain ⟨i,hi,x⟩ := List.any_eq_true.mp ok
    have nil : ps = [] := List.length_eq_zero_iff.mp (by omega)
    simpa [nil] using hit _ hi x
  | succ n ih =>
    simp only [run,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
    obtain ⟨⟨len,yes,pairs⟩,branches⟩ := ok
    have early : ∀ j ∈ select m (n+2), ∃ p ∈ ps, Four.Hit b p j := by
      intro j hj
      obtain ⟨small,code,x⟩ := yes j hj
      have e : exponent j = j := by unfold exponent; split <;> omega
      rw [← e]
      exact hit _ code x
    obtain ⟨i,hi,j,hj,key,p,hp,a,c⟩ := shared (by omega) pairs early
    have op := option_mem (prime p hp) hi hj key a c
    have br := branches _ op
    let next := live.filter fun s => !s.contains p
    have hm : target ∈ next := List.mem_filter.mpr ⟨mem,by simp [avoid p hp]⟩
    have non : next.isEmpty = false := by
      cases e : next with
      | nil => rw [e] at hm; simp at hm
      | cons _ _ => rfl
    change (used.contains p || (next.isEmpty ||
      run rules codes n (reduceMask m (mask (b%p,p))) (p::used) next)) = true at br
    have notUsed : used.contains p = false := by simp [fresh p hp]
    rw [notUsed,non,Bool.false_or,Bool.false_or] at br
    refine ih (ps := ps.erase p) br hm (by rw [List.length_erase_of_mem hp]; omega)
      (nd.erase p) (fun _ h => prime _ (List.mem_of_mem_erase h)) ?_
      (fun _ h => avoid _ (List.mem_of_mem_erase h)) ?_
    · intro q hq
      have ne : q ≠ p := by
        rintro rfl
        exact (List.Nodup.not_mem_erase nd) hq
      simp [ne,fresh _ (List.mem_of_mem_erase hq)]
    · intro t ht x
      rw [reduceMask,Nat.testBit_xor,Nat.testBit_and] at x
      have old : m.testBit t = true := by
        by_contra! h
        simp [h] at x
      obtain ⟨q,hq,z⟩ := hit t ht old
      have ne : q ≠ p := by
        rintro rfl
        simp [old,covered ht z] at x
      exact ⟨q,(List.mem_erase_of_ne ne).mpr hq,z⟩

#print axioms impossible
end ModularCovers.Sieve
