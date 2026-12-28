import FiveTables

namespace ModularCovers.Five
open Four
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def Fits (b p m : Nat) : Prop :=
  ∀ j ∈ tests, Hit b p j → m.testBit j = true

private theorem sparse (b p : Nat)
    (h : ∀ i ∈ early, ∀ j ∈ early, Hit b p i → Hit b p j → i = j) :
    ∃ m ∈ patterns, Fits b p m := by
  have rows : ∀ i ∈ early, ∃ m ∈ patterns, ∀ j ∈ tests,
      j ∉ early ∨ j = i → m.testBit j = true := by decide +kernel
  obtain ⟨i, hi, pick⟩ : ∃ i ∈ early, ∀ j ∈ early, Hit b p j → j = i := by
    by_cases a : ∃ i ∈ early, Hit b p i
    · obtain ⟨i,hi,hit⟩ := a
      exact ⟨i,hi,fun j hj e => h j hj i hi e hit⟩
    · exact ⟨3,by decide,fun j hj e => (a ⟨j,hj,e⟩).elim⟩
  obtain ⟨m,hm,ok⟩ := rows i hi
  refine ⟨m,hm,fun j hj e => ok j hj ?_⟩
  by_cases u : j ∈ early
  · exact .inr (pick j u e)
  · exact .inl u

private theorem outside {p b : Nat} (hp : p.Prime) (out : p ∉ primes)
    {l : List Nat} (pairs : l.Pairwise (Joint primes)) {i j : Nat}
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

private def accepts (p a : Nat) : Bool :=
  (early.filter (seen p a)).length ≤ 1 ||
    (let v := bits (tests.filter (seen p a))
     patterns.any fun m => v ||| m == m)

private theorem allAccepted : primes.all (fun p => wanted.contains p ||
    (List.range p).all (accepts p)) = true := by native_decide

theorem fits_of_prime {p b : Nat} (hp : p.Prime) (avoid : p ∉ wanted) :
    ∃ m ∈ patterns, Fits b p m := by
  by_cases inside : p ∈ primes
  · have ok := List.all_eq_true.mp allAccepted p inside
    simp only [Bool.or_eq_true, List.contains_iff_mem, avoid, false_or] at ok
    have h := List.all_eq_true.mp ok (b%p) (List.mem_range.mpr (Nat.mod_lt b hp.pos))
    simp only [accepts, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, beq_iff_eq] at h
    rcases h with h|⟨m,hm,e⟩
    · apply sparse
      intro i hi j hj a c
      have u := List.mem_filter.mpr ⟨hi,seen_of_hit a⟩
      have v := List.mem_filter.mpr ⟨hj,seen_of_hit c⟩
      generalize early.filter (seen p (b%p)) = l at h u v
      match l with
      | [] => simp at u
      | [_] => simp at u v; exact u.trans v.symm
      | _::_::_ => simp at h
    · refine ⟨m,hm,fun j hj a => ?_⟩
      have hb := (bits_spec _ j).mpr (List.mem_filter.mpr ⟨hj,seen_of_hit a⟩)
      have eq := congrArg (fun n : Nat => n.testBit j) e
      simpa [Nat.testBit_or, hb] using eq.symm
  · exact sparse b p fun _ hi _ hj => outside hp inside earlyJoint hi hj

end ModularCovers.Five
