import SixSearch
import SieveRules

namespace ModularCovers.Sieve.Plan
open Periodic Six
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

def active (p : Nat) :=
  if p > 599 then 131071 else
    Four.bits ((List.range 17).filter fun i => !(answers[i]?.getD []).contains p)

def tag (p : Nat) := if p > 599 then 0 else 2^p

theorem allowed {a p i} (ha : answers[i]? = some a) (hp : p ∉ a) :
    (active p).testBit i = true := by
  have mem : i < 17 := by
    have h := (List.getElem?_eq_some_iff.mp ha).choose
    rw [show answers.length = 17 by decide +kernel] at h
    exact h
  unfold active
  split
  · exact (show ∀ j ∈ List.range 17, (131071 : Nat).testBit j = true by decide +kernel)
      _ (List.mem_range.mpr mem)
  · apply (Four.bits_spec ..).mpr
    exact List.mem_filter.mpr ⟨List.mem_range.mpr mem,by simp [ha,hp]⟩

def sub (a b : Nat) : Bool := a &&& b == a

theorem bit {a b i : Nat} (s : sub a b) (h : a.testBit i) : b.testBit i := by
  have e := congrArg (fun x : Nat => x.testBit i) (beq_iff_eq.mp s)
  simpa [Nat.testBit_and,h] using e

abbrev Misses := List (List (List Nat))
def pairs (ms : Misses) := tables.zip ms
def correct (z : Table × List (List Nat)) : Bool :=
  z.1.2.length == z.2.length &&
  (z.1.2.zip z.2).all fun r => r.2.all fun i => !possible r.1 (exponent i)

abbrev State := Nat × Nat × Nat
abbrev Branch := Nat × Nat
abbrev Node := State × List Nat × List Branch
abbrev Layer := List (List State)

def ref (prev : Layer) (r : Nat) := ((prev[r/32]?.getD [])[r%32]?)
def child (prev : Layer) (n : Nat) (z : State) (p miss r : Nat) : Bool :=
  let next := z.2.2 &&& active p
  z.2.1 &&& tag p != 0 || next == 0 ||
    if n == 0 then (z.1 &&& miss) != 0
    else match ref prev r with
      | none => false
      | some w => sub w.1 (z.1 &&& miss) && sub w.2.1 (z.2.1 ||| tag p) && sub next w.2.2

def branchOK (prev : Layer) (n : Nat) (z : State) (word : Nat)
    (rs : List (Slot × List Nat)) : Bool :=
  rs.zipIdx.all fun y =>
    child prev n z y.1.1.2 (Four.bits y.1.2) ((word >>> (12*y.2)) % 4096)

def accepts (ms : Misses) (prev : Layer) (n : Nat) (z : State) (i j : Nat) (br : Branch) :=
  match (pairs ms)[br.1]? with
  | none => false
  | some t => t.1.1 == (i,j) && branchOK prev n z br.2 (t.1.2.zip t.2)

def checkNode (ms : Misses) (prev : Layer) (n : Nat) (node : Node) : Prop :=
  node.2.1.length = n+2 ∧
  (∀ i ∈ node.2.1, i ≤ 180 ∧ node.1.1.testBit i = true) ∧
  node.2.1.Pairwise fun i j => ∃ br ∈ node.2.2,
    accepts ms prev n node.1 i j br = true

def Safe (n : Nat) (z : State) : Prop :=
  ∀ {b : Nat} {ps a : List Nat} {i : Nat}, answers[i]? = some a →
    z.2.2.testBit i → ps.length ≤ n → ps.Nodup → (∀ p ∈ ps, p.Prime) →
    (∀ p ∈ ps, z.2.1 &&& tag p = 0) → (∀ p ∈ ps, p ∉ a) →
    (∀ j, z.1.testBit j → ∃ p ∈ ps, Four.Hit b p (exponent j)) → False

def Valid (n : Nat) (prev : Layer) := ∀ xs ∈ prev, ∀ z ∈ xs, Safe n z

theorem nextSafe {prev n r w} (h : Valid n prev) (e : ref prev r = some w) : Safe n w := by
  unfold ref at e
  cases v : prev[r/32]? with
  | none => simp [v] at e
  | some xs =>
    rw [v] at e
    exact h xs (List.mem_of_getElem? v) _ (List.mem_of_getElem? e)

theorem shared {b : Nat} {ps js : List Nat} {R : Nat → Nat → Prop}
    (size : ps.length < js.length) (pairs : js.Pairwise R)
    (hit : ∀ i ∈ js, ∃ p ∈ ps, Four.Hit b p i) :
    ∃ i j, R i j ∧ ∃ p ∈ ps, Four.Hit b p i ∧ Four.Hit b p j := by
  induction js generalizing ps with
  | nil => simp at size
  | cons i js ih =>
    obtain ⟨p,hp,a⟩ := hit i (by simp)
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp pairs
    by_cases w : ∃ j ∈ js, Four.Hit b p j
    · obtain ⟨j,hj,c⟩ := w
      exact ⟨i,j,head j hj,p,hp,a,c⟩
    have h : ∀ j ∈ js, ∃ q ∈ ps.erase p, Four.Hit b q j := by
      intro j hj
      obtain ⟨q,hq,y⟩ := hit j (List.mem_cons_of_mem _ hj)
      have ne : q ≠ p := by rintro rfl; exact w ⟨j,hj,y⟩
      exact ⟨q,(List.mem_erase_of_ne ne).mpr hq,y⟩
    have sz : (ps.erase p).length < js.length := by
      rw [List.length_erase_of_mem hp]
      simp only [List.length_cons] at size
      have := List.length_pos_of_mem hp
      omega
    obtain ⟨u,v,key,q,hq,x,y⟩ := ih sz tail h
    exact ⟨u,v,key,q,List.mem_of_mem_erase hq,x,y⟩

theorem sound {ms prev n node} (good : (pairs ms).all correct)
    (prior : Valid n prev) (ok : checkNode ms prev n node) : Safe (n+1) node.1 := by
  intro b ps a i ha live sz nd pr fresh avoid hits
  obtain ⟨len,yes,pair⟩ := ok
  have early (j) (hj : j ∈ node.2.1) : ∃ p ∈ ps, Four.Hit b p j := by
    obtain ⟨le,h⟩ := yes j hj
    have e : exponent j = j := by unfold exponent; split <;> omega
    rw [← e]
    exact hits _ h
  obtain ⟨j,k,⟨br,_,acc⟩,p,hp,hj,hk⟩ := shared (by omega) pair early
  unfold accepts at acc
  cases e : (pairs ms)[br.1]? with
  | none => simp [e] at acc
  | some t =>
    simp only [e,Bool.and_eq_true,beq_iff_eq] at acc
    have mt := List.mem_of_getElem? e
    have cert := List.all_eq_true.mp good _ mt
    simp only [correct,Bool.and_eq_true,beq_iff_eq] at cert
    have key : t.1 ∈ tables := (List.of_mem_zip (show (t.1,t.2) ∈ tables.zip ms from mt)).1
    have root : (b%p,p) ∈ t.1.2 := joint key (pr _ hp)
      (by rw [acc.1]; exact hj) (by rw [acc.1]; exact hk)
    obtain ⟨d,hd,v⟩ := List.mem_iff_getElem.mp root
    have hd' : d < t.2.length := cert.1 ▸ hd
    let xs := t.2[d]
    have mem : ((b%p,p),xs) ∈ t.1.2.zip t.2 := by
      exact List.mem_iff_getElem.mpr ⟨d,by simp [hd,hd'],by simp [v,xs]⟩
    have miss := List.all_eq_true.mp cert.2 _ mem
    have steps := List.all_eq_true.mp acc.2
    obtain ⟨l,hl,eq⟩ := List.mem_iff_getElem.mp mem
    have step := steps _ (List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_some_iff.mpr ⟨hl,eq⟩))
    have nextBit : (node.1.2.2 &&& active p).testBit i := by
      rw [Nat.testBit_and,live,allowed ha (avoid p hp)]; rfl
    have nz : node.1.2.2 &&& active p ≠ 0 := by
      intro z; simp [z] at nextBit
    have rest (j : Nat) (h : (node.1.1 &&& Four.bits xs).testBit j) :
        ∃ q ∈ ps.erase p, Four.Hit b q (exponent j) := by
      rw [Nat.testBit_and,Bool.and_eq_true,Four.bits_spec] at h
      obtain ⟨q,hq,f⟩ := hits _ h.1
      have ne : q ≠ p := by
        rintro rfl
        have no := List.all_eq_true.mp miss _ h.2
        exact Bool.eq_false_iff.mp (by simpa only [Bool.not_eq_true'] using no)
          (possible_of_hit (TestBound.at_iff.mpr f))
      exact ⟨q,(List.mem_erase_of_ne ne).mpr hq,f⟩
    change child prev n node.1 p (Four.bits xs) _ = true at step
    simp only [child,fresh p hp,bne_self_eq_false,beq_eq_false_iff_ne.mpr nz,Bool.false_or] at step
    have smaller : (ps.erase p).length ≤ n := by rw [List.length_erase_of_mem hp]; omega
    split at step
    · rename_i zero
      obtain ⟨j,hj⟩ := Nat.exists_testBit_of_ne_zero (bne_iff_ne.mp step)
      obtain ⟨q,hq,_⟩ := rest _ hj
      have := List.length_pos_of_mem hq
      simp at zero
      omega
    · split at step
      · contradiction
      · rename_i w ew
        obtain ⟨⟨s,tg⟩,lve⟩ := (show (sub w.1 (node.1.1 &&& Four.bits xs) = true ∧
          sub w.2.1 (node.1.2.1 ||| tag p) = true) ∧ _ from by
            simpa only [Bool.and_eq_true] using step)
        refine nextSafe prior ew ha (bit lve nextBit) smaller (nd.erase _)
          (fun _ h => pr _ (List.mem_of_mem_erase h)) ?_
          (fun _ h => avoid _ (List.mem_of_mem_erase h)) (fun j h => rest j (bit s h))
        intro q hq
        have ne : q ≠ p := by rintro rfl; exact nd.not_mem_erase hq
        by_contra non
        obtain ⟨j,hj⟩ := Nat.exists_testBit_of_ne_zero non
        rw [Nat.testBit_and,Bool.and_eq_true] at hj
        have alt := bit tg hj.1
        rw [Nat.testBit_or,Bool.or_eq_true] at alt
        rcases alt with h|h
        · have z := congrArg (fun m : Nat => m.testBit j) (fresh q (List.mem_of_mem_erase hq))
          simp [Nat.testBit_and,h,hj.2] at z
        · have y := hj.2
          unfold tag at y h
          split at y <;> split at h <;> simp_all only [Nat.zero_testBit,Nat.testBit_two_pow,
            decide_eq_true_eq,Bool.false_eq_true] <;> omega

end ModularCovers.Sieve.Plan
