import Sieve
namespace Sieve
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

/-- Residues of inv * 2^k for positive exponents through K. -/
def forbidden (p inv : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => forbidden p inv k ||| 2^((inv * 2^(k+1)) % p)

def maskOK (m p K mask inv : Nat) : Bool :=
  decide (1 < p ∧ m * inv % p = 1 ∧ (mask ||| forbidden p inv K) = 2^p - 1)

theorem maskPass {m i p K mask inv : Nat}
    (h : Clear (m*i)) (ht : 2^K + p < m*i) (hc : maskOK m p K mask inv) :
    mask.testBit (i % p) := by
  obtain ⟨hp, hi, eq⟩ := of_decide_eq_true hc
  have allBits : (mask ||| forbidden p inv K).testBit (i % p) := by
    rw [eq]
    simp [Nat.mod_lt i (show 0 < p by omega)]
  rw [Nat.testBit_or, Bool.or_eq_true] at allBits
  rcases allBits with kept | bad
  · exact kept
  exfalso
  clear eq hc
  induction K with
  | zero => simp [forbidden] at bad
  | succ k ih =>
    rw [forbidden, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow,
        decide_eq_true_eq] at bad
    rcases bad with prev | e
    · exact ih (Nat.lt_of_le_of_lt (Nat.add_le_add_right
        (Nat.pow_le_pow_right (by decide) (Nat.le_succ k)) _) ht) prev
    apply h p (k+1) hp (by omega) ht
    calc
      m*i % p = m*(i%p) % p := (Nat.mul_mod_mod ..).symm
      _ = m*(inv*2^(k+1)) % p := by rw [← e, Nat.mul_mod_mod]
      _ = 2^(k+1) % p := by rw [← Nat.mul_assoc, ← Nat.mod_mul_mod, hi, Nat.one_mul]

theorem keep {i x m : Nat} (h : Clear (m*i)) (prev : x.testBit i)
    (p K z c d : Nat) (hp : 1 < p) (ht : 2^K + p < m*i)
    (hi : i < p * 2^d) (hc : check m p K z c) :
    (x &&& tile p z d).testBit i := by
  rw [Nat.testBit_and, Bool.and_eq_true]
  exact ⟨prev, bit_tile hi (passes h hp ht hc)⟩

private theorem keepMask {i x m lo stop : Nat} (h : Clear (m*i))
    (lower : lo < m*i) (upper : i < stop) (prev : x.testBit i)
    (p K z inv d : Nat)
    (bounds : 2^K + p ≤ lo ∧ stop ≤ p * 2^d) (hc : maskOK m p K z inv) :
    (x &&& tile p z d).testBit i := by
  rw [Nat.testBit_and, Bool.and_eq_true]
  exact ⟨prev, bit_tile (Nat.lt_of_lt_of_le upper bounds.2)
    (maskPass h (Nat.lt_of_le_of_lt bounds.1 lower) hc)⟩

theorem dead {i x : Nat} (hx : x.testBit i) (e : x = 0) : False := by
  simp [e] at hx

theorem dvd3 {n : Nat} (h : Clear n) (lo : 7 < n) : 3 ∣ n :=
  force (p:=3) (K:=2) (code:=4224) h (by decide) lo (by decide +kernel)

theorem dvd5 {n : Nat} (h : Clear n) (lo : 21 < n) : 5 ∣ n :=
  force (p:=5) (K:=4) (code:=34345216) h (by decide) lo (by decide +kernel)

theorem dvd15 {n : Nat} (h : Clear n) (lo : 21 < n) : 15 ∣ n :=
  Nat.Coprime.mul_dvd_of_dvd_of_dvd (m:=3) (n:=5) (by decide)
    (dvd3 h (by omega)) (dvd5 h lo)

theorem dvd11 {n : Nat} (h : Clear n) (lo : 1035 < n) : 11 ∣ n :=
  force (p:=11) (K:=10) (code:=5873569748152750720) h (by decide) lo (by decide +kernel)

theorem dvd165 {n : Nat} (h : Clear n) (lo : 1035 < n) : 165 ∣ n :=
  Nat.Coprime.mul_dvd_of_dvd_of_dvd (m:=15) (n:=11) (by decide)
    (dvd15 h (by omega)) (dvd11 h lo)

theorem dvd13 {n : Nat} (h : Clear n) (lo : 4109 < n) : 13 ∣ n :=
  force (p:=13) (K:=12) (code:=28862381954672620475136) h (by decide) lo (by decide +kernel)

theorem dvd2145 {n : Nat} (h : Clear n) (lo : 4109 < n) : 2145 ∣ n :=
  Nat.Coprime.mul_dvd_of_dvd_of_dvd (m:=165) (n:=13) (by decide)
    (dvd165 h (by omega)) (dvd13 h lo)

theorem dvd19 {n : Nat} (h : Clear n) (lo : 262163 < n) : 19 ∣ n :=
  force (p:=19) (K:=18) (code:=2971703673908048670609566042690688) h (by decide) lo (by decide +kernel)

theorem dvd40755 {n : Nat} (h : Clear n) (lo : 262163 < n) : 40755 ∣ n :=
  Nat.Coprime.mul_dvd_of_dvd_of_dvd (m:=2145) (n:=19) (by decide)
    (dvd2145 h (by omega)) (dvd19 h lo)

theorem dvd29 {n : Nat} (h : Clear n) (lo : 268435485 < n) : 29 ∣ n :=
  force (p:=29) (K:=28) (code:=5327470521109204196063143671878030373354884279047936) h (by decide) lo (by decide +kernel)

theorem dvd1181895 {n : Nat} (h : Clear n) (lo : 268435485 < n) : 1181895 ∣ n :=
  Nat.Coprime.mul_dvd_of_dvd_of_dvd (m:=40755) (n:=29) (by decide)
    (dvd40755 h (by omega)) (dvd29 h lo)

theorem dvd37 {n : Nat} (h : Clear n) (lo : 68719476773 < n) : 37 ∣ n :=
  force (p:=37) (K:=36) (code:=1927099591673215374311082307204349858495420952548674591831439710464) h (by decide) lo (by decide +kernel)

theorem dvd43730115 {n : Nat} (h : Clear n) (lo : 68719476773 < n) : 43730115 ∣ n :=
  Nat.Coprime.mul_dvd_of_dvd_of_dvd (m:=1181895) (n:=37) (by decide)
    (dvd1181895 h (by omega)) (dvd37 h lo)

theorem band0 {n : Nat} (h : Clear n) (lo : 105 < n) (hi : n ≤ 273) : False := by
  obtain ⟨i, rfl⟩ := dvd15 h (by omega)
  have ib : i < 19 := by omega
  have b0 := inside (a:=8) (b:=19) (i:=i) (by omega) ib
  have b1 := keepMask h lo ib b0 2 6 2 1 4
    (by decide) (by decide +kernel)
  have b2 := keepMask h lo ib b1 7 6 105 1 2
    (by decide) (by decide +kernel)
  have b3 := keepMask h lo ib b2 11 6 1673 3 1
    (by decide) (by decide +kernel)
  exact dead b3 (by decide +kernel)

theorem band1 {n : Nat} (h : Clear n) (lo : 273 < n) (hi : n ≤ 1035) : False := by
  obtain ⟨i, rfl⟩ := dvd15 h (by omega)
  have ib : i < 70 := by omega
  have b0 := inside (a:=19) (b:=70) (i:=i) (by omega) ib
  have b1 := keepMask h lo ib b0 2 8 2 1 6
    (by decide) (by decide +kernel)
  have b2 := keepMask h lo ib b1 7 8 105 1 4
    (by decide) (by decide +kernel)
  have b3 := keepMask h lo ib b2 11 8 137 3 3
    (by decide) (by decide +kernel)
  have b4 := keepMask h lo ib b3 13 8 1697 7 3
    (by decide) (by decide +kernel)
  have b5 := keepMask h lo ib b4 17 8 23785 8 3
    (by decide) (by decide +kernel)
  exact dead b5 (by decide +kernel)

theorem band2 {n : Nat} (h : Clear n) (lo : 1035 < n) (hi : n ≤ 4109) : False := by
  obtain ⟨i, rfl⟩ := dvd165 h (by omega)
  have ib : i < 25 := by omega
  have b0 := inside (a:=7) (b:=25) (i:=i) (by omega) ib
  have b1 := keepMask h lo ib b0 2 9 2 1 4
    (by decide) (by decide +kernel)
  have b2 := keepMask h lo ib b1 7 9 105 2 2
    (by decide) (by decide +kernel)
  have b3 := keepMask h lo ib b2 13 9 281 3 1
    (by decide) (by decide +kernel)
  have b4 := keepMask h lo ib b3 19 9 453257 3 1
    (by decide) (by decide +kernel)
  have b5 := keepMask h lo ib b4 23 9 8047849 6 1
    (by decide) (by decide +kernel)
  have b6 := keepMask h lo ib b5 47 9 136180525760239 2 0
    (by decide) (by decide +kernel)
  exact dead b6 (by decide +kernel)

theorem band3 {n : Nat} (h : Clear n) (lo : 4109 < n) (hi : n ≤ 262163) : False := by
  obtain ⟨i, rfl⟩ := dvd2145 h (by omega)
  have ib : i < 123 := by omega
  have b0 := inside (a:=2) (b:=123) (i:=i) (by omega) ib
  have b1 := keepMask h lo ib b0 2 11 2 1 6
    (by decide) (by decide +kernel)
  have b2 := keepMask h lo ib b1 7 11 23 5 5
    (by decide) (by decide +kernel)
  have b3 := keepMask h lo ib b2 17 11 107287 6 3
    (by decide) (by decide +kernel)
  have b4 := keepMask h lo ib b3 19 11 91025 9 3
    (by decide) (by decide +kernel)
  have b5 := keepMask h lo ib b4 23 11 8047777 4 3
    (by decide) (by decide +kernel)
  have b6 := keepMask h lo ib b5 139 11 673075198683781185937835376771141122129919 95 0
    (by decide) (by decide +kernel)
  exact dead b6 (by decide +kernel)

theorem band4 {n : Nat} (h : Clear n) (lo : 262163 < n) (hi : n ≤ 268435485) : False := by
  obtain ⟨i, rfl⟩ := dvd40755 h (by omega)
  have ib : i < 6587 := by omega
  have b0 := inside (a:=7) (b:=6587) (i:=i) (by omega) ib
  have b1 := keepMask h lo ib b0 2 17 2 1 12
    (by decide) (by decide +kernel)
  have b2 := keepMask h lo ib b1 7 17 105 1 10
    (by decide) (by decide +kernel)
  have b3 := keepMask h lo ib b2 17 17 107287 3 9
    (by decide) (by decide +kernel)
  have b4 := keepMask h lo ib b3 23 17 340831 22 9
    (by decide) (by decide +kernel)
  have b5 := keepMask h lo ib b4 29 17 5344543 3 8
    (by decide) (by decide +kernel)
  have b6 := keepMask h lo ib b5 31 17 2130571191 3 8
    (by decide) (by decide +kernel)
  have b7 := keepMask h lo ib b6 37 17 128019047189 35 8
    (by decide) (by decide +kernel)
  have b8 := keepMask h lo ib b7 41 17 330669160651 1 8
    (by decide) (by decide +kernel)
  have b9 := keepMask h lo ib b8 43 17 7273500371863 19 8
    (by decide) (by decide +kernel)
  have b10 := keepMask h lo ib b9 47 17 136111369796919 8 8
    (by decide) (by decide +kernel)
  have b11 := keepMask h lo ib b10 53 17 1577865713024511 26 7
    (by decide) (by decide +kernel)
  have b12 := keepMask h lo ib b11 59 17 494034720351303551 21 7
    (by decide) (by decide +kernel)
  have b13 := keepMask h lo ib b12 61 17 2287668829190582751 35 7
    (by decide) (by decide +kernel)
  have b14 := keepMask h lo ib b13 67 17 126812335746028730089 60 7
    (by decide) (by decide +kernel)
  have b15 := keepMask h lo ib b14 71 17 2341420874380932447907 1 7
    (by decide) (by decide +kernel)
  have b16 := keepMask h lo ib b15 89 17 618875562206954767737421823 38 7
    (by decide) (by decide +kernel)
  exact dead b16 (by decide +kernel)

theorem band5 {n : Nat} (h : Clear n) (lo : 268435485 < n) (hi : n ≤ 68719476773) : False := by
  obtain ⟨i, rfl⟩ := dvd1181895 h (by omega)
  have ib : i < 58144 := by omega
  have b0 := inside (a:=228) (b:=58144) (i:=i) (by omega) ib
  have b1 := keepMask h lo ib b0 2 27 2 1 15
    (by decide) (by decide +kernel)
  have b2 := keepMask h lo ib b1 7 27 105 1 14
    (by decide) (by decide +kernel)
  have b3 := keepMask h lo ib b2 17 27 23785 13 12
    (by decide) (by decide +kernel)
  have b4 := keepMask h lo ib b3 23 27 340831 19 12
    (by decide) (by decide +kernel)
  have b5 := keepMask h lo ib b4 31 27 1844952959 14 11
    (by decide) (by decide +kernel)
  have b6 := keepMask h lo ib b5 37 27 289429705 28 11
    (by decide) (by decide +kernel)
  have b7 := keepMask h lo ib b6 41 27 1870503675703 17 11
    (by decide) (by decide +kernel)
  have b8 := keepMask h lo ib b7 43 27 8708213513599 14 11
    (by decide) (by decide +kernel)
  have b9 := keepMask h lo ib b8 47 27 4626135339999 10 11
    (by decide) (by decide +kernel)
  have b10 := keepMask h lo ib b9 53 27 7661596023386313 21 11
    (by decide) (by decide +kernel)
  have b11 := keepMask h lo ib b10 59 27 571639162875824257 17 10
    (by decide) (by decide +kernel)
  have b12 := keepMask h lo ib b11 61 27 2189225900046655081 58 10
    (by decide) (by decide +kernel)
  have b13 := keepMask h lo ib b12 67 27 27013609562760256343 9 10
    (by decide) (by decide +kernel)
  have b14 := keepMask h lo ib b13 71 27 2360875552519634479233 49 10
    (by decide) (by decide +kernel)
  have b15 := keepMask h lo ib b14 73 27 9444732613620665937847 38 10
    (by decide) (by decide +kernel)
  have b16 := keepMask h lo ib b15 79 27 519294250121603353860809 23 10
    (by decide) (by decide +kernel)
  have b17 := keepMask h lo ib b16 83 27 9671378521679485751692833 73 10
    (by decide) (by decide +kernel)
  have b18 := keepMask h lo ib b17 89 27 618667622167054078346985193 32 10
    (by decide) (by decide +kernel)
  have b19 := keepMask h lo ib b18 101 27 444144203258618323131984502783 72 10
    (by decide) (by decide +kernel)
  have b20 := keepMask h lo ib b19 103 27 10041181858875473107602902086623 24 10
    (by decide) (by decide +kernel)
  have b21 := keepMask h lo ib b20 107 27 161517632006452421906736310906807 103 10
    (by decide) (by decide +kernel)
  have b22 := keepMask h lo ib b21 113 27 2473344726595399841772314428325481 109 10
    (by decide) (by decide +kernel)
  exact dead b22 (by decide +kernel)

theorem band6 {n : Nat} (h : Clear n) (lo : 68719476773 < n) (hi : n ≤ 17592186044415) : False := by
  obtain ⟨i, rfl⟩ := dvd43730115 h (by omega)
  have ib : i < 402290 := by omega
  have b0 := inside (a:=1572) (b:=402290) (i:=i) (by omega) ib
  have b1 := keepMask h lo ib b0 2 35 2 1 18
    (by decide) (by decide +kernel)
  have b2 := keepMask h lo ib b1 7 35 105 4 16
    (by decide) (by decide +kernel)
  have b3 := keepMask h lo ib b2 17 35 107287 10 15
    (by decide) (by decide +kernel)
  have b4 := keepMask h lo ib b3 23 35 8047777 3 15
    (by decide) (by decide +kernel)
  have b5 := keepMask h lo ib b4 31 35 394231807 23 14
    (by decide) (by decide +kernel)
  have b6 := keepMask h lo ib b5 41 35 1870503675703 6 14
    (by decide) (by decide +kernel)
  have b7 := keepMask h lo ib b6 43 35 7273500371863 12 14
    (by decide) (by decide +kernel)
  have b8 := keepMask h lo ib b7 47 35 4626135339999 46 14
    (by decide) (by decide +kernel)
  have b9 := keepMask h lo ib b8 53 35 1341130022585383 2 13
    (by decide) (by decide +kernel)
  have b10 := keepMask h lo ib b9 59 35 570436305432742401 18 13
    (by decide) (by decide +kernel)
  have b11 := keepMask h lo ib b10 61 35 413819498590789761 23 13
    (by decide) (by decide +kernel)
  have b12 := keepMask h lo ib b11 67 35 126771792972404002889 60 13
    (by decide) (by decide +kernel)
  have b13 := keepMask h lo ib b12 71 35 2341131200001827039361 9 13
    (by decide) (by decide +kernel)
  have b14 := keepMask h lo ib b13 73 35 9444732613620665937847 3 13
    (by decide) (by decide +kernel)
  have b15 := keepMask h lo ib b14 79 35 90006347645284565987127 54 13
    (by decide) (by decide +kernel)
  have b16 := keepMask h lo ib b15 83 35 9354110960588614945852833 76 13
    (by decide) (by decide +kernel)
  have b17 := keepMask h lo ib b16 89 35 526902649706345079186128895 61 13
    (by decide) (by decide +kernel)
  have b18 := keepMask h lo ib b17 97 35 153343531425527981259583069023 83 13
    (by decide) (by decide +kernel)
  have b19 := keepMask h lo ib b18 101 35 2173503439175079552662923261545 62 12
    (by decide) (by decide +kernel)
  have b20 := keepMask h lo ib b19 103 35 9809419865673161636066521866217 9 12
    (by decide) (by decide +kernel)
  have b21 := keepMask h lo ib b20 113 35 8921638867623431046925341962399671 6 12
    (by decide) (by decide +kernel)
  have b22 := keepMask h lo ib b21 139 35 127914262466498023084090474213181364606463 7 12
    (by decide) (by decide +kernel)
  have b23 := keepMask h lo ib b22 157 35 150975729195846354581615171251933912714192484351 140 12
    (by decide) (by decide +kernel)
  exact dead b23 (by decide +kernel)

theorem exclude {n : Nat} (h : Clear n) (lo : 105 < n) (hi : n < 2^44) : False := by
  by_cases e0 : n ≤ 273
  · exact band0 h (by omega) e0
  by_cases e1 : n ≤ 1035
  · exact band1 h (by omega) e1
  by_cases e2 : n ≤ 4109
  · exact band2 h (by omega) e2
  by_cases e3 : n ≤ 262163
  · exact band3 h (by omega) e3
  by_cases e4 : n ≤ 268435485
  · exact band4 h (by omega) e4
  by_cases e5 : n ≤ 68719476773
  · exact band5 h (by omega) e5
  exact band6 h (by omega) (by omega)
end Sieve
