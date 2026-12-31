import SampleBounds

namespace ModularCovers.Six
open AnchorPattern Sample
def indices := [2,3,6,18,54,162]
def bigBound : Nat := 2^2048

def testAt (n : Nat) : Bool :=
  indices.all fun i => indices.all fun j =>
    decide (i ≥ j) || ((List.range' 1 (i-1)).all fun k =>
      (List.range' 1 (j-1)).all fun t => small (base n) i k j t)

set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000


-- Each sample covers every pair. Separate declarations keep reductions small.
private theorem sample0 : testAt 0 = true := by decide +kernel
private theorem sample1 : testAt 1 = true := by decide +kernel
private theorem sample2 : testAt 2 = true := by decide +kernel
private theorem sample3 : testAt 3 = true := by decide +kernel
private theorem sample4 : testAt 4 = true := by decide +kernel
private theorem sample5 : testAt 5 = true := by decide +kernel
private theorem sample6 : testAt 6 = true := by decide +kernel
private theorem sample7 : testAt 7 = true := by decide +kernel
private theorem sample8 : testAt 8 = true := by decide +kernel
private theorem sample9 : testAt 9 = true := by decide +kernel
private theorem sample10 : testAt 10 = true := by decide +kernel
private theorem sample11 : testAt 11 = true := by decide +kernel
private theorem sample12 : testAt 12 = true := by decide +kernel
private theorem sample13 : testAt 13 = true := by decide +kernel
private theorem sample14 : testAt 14 = true := by decide +kernel
private theorem sample15 : testAt 15 = true := by decide +kernel
private theorem sample16 : testAt 16 = true := by decide +kernel
private theorem sample17 : testAt 17 = true := by decide +kernel
private theorem sample18 : testAt 18 = true := by decide +kernel
private theorem sample19 : testAt 19 = true := by decide +kernel
private theorem sample20 : testAt 20 = true := by decide +kernel
private theorem sample21 : testAt 21 = true := by decide +kernel
private theorem sample22 : testAt 22 = true := by decide +kernel
private theorem sample23 : testAt 23 = true := by decide +kernel
private theorem sample24 : testAt 24 = true := by decide +kernel
private theorem sample25 : testAt 25 = true := by decide +kernel
private theorem sample26 : testAt 26 = true := by decide +kernel
private theorem sample27 : testAt 27 = true := by decide +kernel
private theorem sample28 : testAt 28 = true := by decide +kernel
private theorem sample29 : testAt 29 = true := by decide +kernel
private theorem sample30 : testAt 30 = true := by decide +kernel
private theorem sample31 : testAt 31 = true := by decide +kernel
private theorem sample32 : testAt 32 = true := by decide +kernel
private theorem sample33 : testAt 33 = true := by decide +kernel
private theorem sample34 : testAt 34 = true := by decide +kernel
private theorem sample35 : testAt 35 = true := by decide +kernel
private theorem sample36 : testAt 36 = true := by decide +kernel
private theorem sample37 : testAt 37 = true := by decide +kernel
private theorem sample38 : testAt 38 = true := by decide +kernel
private theorem sample39 : testAt 39 = true := by decide +kernel
private theorem sample40 : testAt 40 = true := by decide +kernel
private theorem sample41 : testAt 41 = true := by decide +kernel
private theorem sample42 : testAt 42 = true := by decide +kernel
private theorem sample43 : testAt 43 = true := by decide +kernel
private theorem sample44 : testAt 44 = true := by decide +kernel
private theorem sample45 : testAt 45 = true := by decide +kernel
private theorem sample46 : testAt 46 = true := by decide +kernel
private theorem sample47 : testAt 47 = true := by decide +kernel
private theorem sample48 : testAt 48 = true := by decide +kernel
private theorem sample49 : testAt 49 = true := by decide +kernel
private theorem sample50 : testAt 50 = true := by decide +kernel
private theorem sample51 : testAt 51 = true := by decide +kernel
private theorem sample52 : testAt 52 = true := by decide +kernel
private theorem sample53 : testAt 53 = true := by decide +kernel
private theorem sample54 : testAt 54 = true := by decide +kernel

private theorem all_tests : (List.range 55).all testAt := by
  rw [show List.range 55 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54] by decide +kernel]
  simp only [List.all_cons, List.all_nil, sample0, sample1, sample2, sample3, sample4, sample5, sample6, sample7, sample8, sample9, sample10, sample11, sample12, sample13, sample14, sample15, sample16, sample17, sample18, sample19, sample20, sample21, sample22, sample23, sample24, sample25, sample26, sample27, sample28, sample29, sample30, sample31, sample32, sample33, sample34, sample35, sample36, sample37, sample38, sample39, sample40, sample41, sample42, sample43, sample44, sample45, sample46, sample47, sample48, sample49, sample50, sample51, sample52, sample53, sample54, Bool.and_self]

private noncomputable def bound : Nat :=
  (Finset.range 163).sup fun i => (Finset.range 163).sup fun k =>
    (Finset.range 163).sup fun j => (Finset.range 163).sup fun t => size i k j t

theorem special_pairs : ∃ M, bigBound ≤ M ∧ indices.Pairwise (Bounded M) := by
  refine ⟨max bigBound bound,le_max_left ..,?_⟩
  have facts : indices.Pairwise (fun i j => i ∈ indices ∧ j ∈ indices ∧ i < j ∧ i ≤ 54 ∧ j ≤ 162) :=
    by decide
  apply facts.imp
  rintro i j ⟨mi,mj,lt,li,lj⟩ p b hp ⟨k,hk,ki,a⟩ ⟨t,ht,tj,c⟩
  have ok (n : Nat) (hn : n < 55) : small (base n) i k j t = true := by
    have w := List.all_eq_true.mp all_tests n (List.mem_range.mpr hn)
    have e := List.all_eq_true.mp (List.all_eq_true.mp w i mi) j mj
    simp only [Bool.or_eq_true,decide_eq_true_eq,ge_iff_le] at e
    have y := e.resolve_left (by omega)
    exact List.all_eq_true.mp (List.all_eq_true.mp y k
      (List.mem_range'.mpr ⟨k-1,by omega,by omega⟩)) t
        (List.mem_range'.mpr ⟨t-1,by omega,by omega⟩)
  apply le_trans (dominates hk ki tj li ok a c)
  apply le_trans _ (le_max_right ..)
  unfold bound
  refine le_trans ?_ (Finset.le_sup (f := _) (Finset.mem_range.mpr (show i < 163 by omega)))
  refine le_trans ?_ (Finset.le_sup (f := _) (Finset.mem_range.mpr (show k < 163 by omega)))
  refine le_trans ?_ (Finset.le_sup (f := _) (Finset.mem_range.mpr (show j < 163 by omega)))
  exact Finset.le_sup (f := _) (Finset.mem_range.mpr (show t < 163 by omega))

#print axioms special_pairs
end ModularCovers.Six
