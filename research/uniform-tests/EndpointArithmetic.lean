import EndpointData

namespace ModularCovers.TestBound.Endpoints
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem residue {c : Spec} {j d : Nat} {rs : List Nat}
    (h : possible c j) (mem : (d,rs) ∈ c.tail) (late : j ∉ c.early) : j%d ∈ rs := by
  have a := (Bool.or_eq_true_iff.mp h).resolve_left (fun e => late (List.contains_iff_mem.mp e))
  exact List.contains_iff_mem.mp (List.all_eq_true.mp a _ mem)

theorem dbl (j d : Nat) (h : j % (2*d) = d) : 2*d ∣ 2*j := by
  refine ⟨2*(j/(2*d))+1,?_⟩
  have e := Nat.mod_add_div j (2*d)
  rw [h] at e
  rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm (2*d) 2, Nat.mul_assoc 2 (2*d)]
  omega

theorem odd6 {j : Nat} (h : possible r6 j) :
    j%22 = 11 ∧ 8250 ∣ 2*j ∧ j%2 = 1 := by
  have a : j%6 = 3 := List.mem_singleton.mp (residue (d:=6) (rs:=[3]) h (by decide) (by simp [r6]))
  have b : j%22 = 11 := List.mem_singleton.mp (residue (d:=22) (rs:=[11]) h (by decide) (by simp [r6]))
  have c : j%250 = 125 := List.mem_singleton.mp (residue (d:=250) (rs:=[125]) h (by decide) (by simp [r6]))
  exact ⟨b,Nat.lcm_dvd (Nat.lcm_dvd (dbl j 3 a) (dbl j 11 b)) (dbl j 125 c),by omega⟩

theorem odd5 {j : Nat} (h : possible r5 j) :
    j%22 = 11 ∧ 858 ∣ 2*j ∧ j%2 = 1 := by
  have b : j%22 = 11 := List.mem_singleton.mp (residue (d:=22) (rs:=[11]) h (by decide) (by simp [r5]))
  have c : j%78 = 39 := List.mem_singleton.mp (residue (d:=78) (rs:=[39]) h (by decide) (by simp [r5]))
  exact ⟨b,Nat.lcm_dvd (dbl j 11 b) (dbl j 39 c),by omega⟩

theorem sep4 {j : Nat} (h : possible r4 j) : j%22 ≠ 11 := by
  intro e
  have z : j%11 = 0 := by omega
  have a := residue (d:=11) (rs:=[1,4,5,6,7,10]) h (by decide) (by simp [r4]; omega)
  rw [z] at a
  exact (by decide : 0 ∉ [1,4,5,6,7,10]) a

theorem sep7 {j : Nat} (h : possible r7 j) : j%22 = 11 :=
  List.mem_singleton.mp (residue (d:=22) (rs:=[11]) h (by decide) (by simp [r7]))

theorem rare9 {j : Nat} (h : possible r9 j) : j%58 = 29 :=
  List.mem_singleton.mp (residue (d:=58) (rs:=[29]) h (by decide) (by simp [r9]))

theorem rare11 {j : Nat} (h : possible r11 j) (a : j%58 = 29) : j%106 = 53 :=
  List.mem_singleton.mp (residue (d:=106) (rs:=[53]) h (by decide) (by simp [r11]; omega))

theorem rare14 {j : Nat} (h : possible r14 j) (a : j%58 = 29) (b : j ≠ 87) : j%210 = 105 :=
  List.mem_singleton.mp (residue (d:=210) (rs:=[105]) h (by decide) (by simp [r14]; omega))

end ModularCovers.TestBound.Endpoints
