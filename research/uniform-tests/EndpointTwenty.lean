import EndpointLower

namespace ModularCovers.TestBound.Endpoints
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def r1 : Spec := ⟨(10398,[7,11,97],45),99,[],
  [(6,[3]),(5,[0,2,3]),(32,[0,2,6,7,8,9,10,11,12,13,16,19,20,21,22,23,24,25,26,30])]⟩
def r12 : Spec := ⟨(79201,[7,47,137],51),99,[],
  [(6,[3]),(23,[3,5,6,7,10,11,12,13,16,17,18,20]),
   (34,[0,2,6,7,8,9,10,11,12,13,14,17,20,21,22,23,24,25,26,27,28,32])]⟩

theorem v1 : verified r1 := by unfold verified Good; decide +kernel
theorem v12 : verified r12 := by unfold verified Good; decide +kernel

def ys : List Nat := [429,1287]
def zs : List Nat := [87,609,1305,1479,1653,1827]
def ws : List Nat := [39,63,81,477,795,1431]

def short (j : Nat) : Prop :=
  (possible r5 j → j ∈ ys) ∧ (possible r9 j → j ∈ zs) ∧ (possible r11 j → j ∈ ws)

theorem shortlist {j : Nat} (e : j%6 = 3) (le : j ≤ 1827) : short j := by
  have t : ∀ i ∈ List.range 305, short (3+6*i) := by unfold short; decide +kernel
  have a := t (j/6) (List.mem_range.mpr (by omega))
  rwa [show 3+6*(j/6)=j by omega] at a

def seen (c : Spec) (y z w : Nat) := possible c y || possible c z || possible c w

theorem unique (y z w : Nat) (a : y ∈ ys) (b : z ∈ zs) (c : w ∈ ws)
    (hit : ∀ r, verified r → ¬possible r 4125 → seen r y z w) :
    y = 1287 ∧ z = 1827 ∧ w = 39 := by
  have t : ∀ i ∈ ys, ∀ j ∈ zs, ∀ k ∈ ws,
      seen r0 i j k → seen r1 i j k → seen r12 i j k → seen r14 i j k →
      i = 1287 ∧ j = 1827 ∧ k = 39 := by decide +kernel
  exact t y a z b w c (hit _ v0 (by decide +kernel)) (hit _ v1 (by decide +kernel))
    (hit _ v12 (by decide +kernel)) (hit _ v14 (by decide +kernel))

/-- With endpoint at most 4125 and every other test at most 1827,
all four additional indices in the 20-test construction are compulsory. -/
theorem rigidity20 {proper : Bool} {T : Finset Nat} (ok : Sufficient proper T)
    (sz : T.card ≤ 20) (bound : ∀ j ∈ T, j = 4125 ∨ j ≤ 1827) :
    4125 ∈ T ∧ 1827 ∈ T ∧ 1287 ∈ T ∧ 39 ∈ T := by
  obtain ⟨m,hm,six⟩ := require ok _ v6
  have mt := (Finset.mem_filter.mp hm).1
  have eq : m = 4125 := by
    rcases bound m mt with h|h
    · exact h
    obtain ⟨_,a,_⟩ := progression 4125 0 (by decide) (by decide) (Nat.lt_succ_of_le h)
      (odd6 six).2.2 (odd6 six).2.1
    simp at a
  subst m
  let F := (T.filter fun j => free j = true).erase 4125
  have sub : F ⊆ T := fun _ h => (Finset.mem_filter.mp (Finset.mem_erase.mp h).2).1
  have small : ∀ j ∈ F, short j := by
    intro j hj
    have a := Finset.mem_erase.mp hj
    have b := (Finset.mem_filter.mp a.2).2
    exact shortlist (eq_of_beq (Bool.and_eq_true_iff.mp b).1) ((bound j (sub hj)).resolve_left a.1)
  have need : ∀ r, verified r → ¬possible r 4125 → detects F r :=
    fun r v no => remove (require ok r v) no
  obtain ⟨y,hy,five⟩ := need _ v5 (by decide +kernel)
  obtain ⟨z,hz,nine⟩ := need _ v9 (by decide +kernel)
  obtain ⟨w,hw,eleven⟩ := need _ v11 (by decide +kernel)
  have a := (small y hy).1 five
  have b := (small z hz).2.1 nine
  have c := (small w hw).2.2 eleven
  have sep : ∀ i ∈ ys, ∀ j ∈ zs, ∀ k ∈ ws, j ≠ i ∧ k ≠ i ∧ k ≠ j := by decide
  obtain ⟨ji,ki,kj⟩ := sep y a z b w c
  have hz' := Finset.mem_erase.mpr ⟨ji,hz⟩
  have hw' := Finset.mem_erase.mpr ⟨kj,Finset.mem_erase.mpr ⟨ki,hw⟩⟩
  have card := reserve ok
  have left : ((F.erase y).erase z).card ≤ 1 := by
    rw [Finset.card_erase_of_mem hz',Finset.card_erase_of_mem hy]
    unfold F
    rw [Finset.card_erase_of_mem hm]
    omega
  have hit : ∀ r, verified r → ¬possible r 4125 → seen r y z w := by
    intro r v no
    by_cases p : possible r y
    · simp [seen,p]
    by_cases q : possible r z
    · simp [seen,q]
    have g := last hw' left (remove (remove (need r v no) p) q)
    simp [seen,g]
  obtain ⟨rfl,rfl,rfl⟩ := unique y z w a b c hit
  exact ⟨mt,sub hz,sub hy,sub hw⟩

#print axioms rigidity20
end ModularCovers.TestBound.Endpoints
