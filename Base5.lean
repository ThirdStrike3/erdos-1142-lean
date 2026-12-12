import Base5To17
import Base5To18
import Base5To19
import Base5To20
namespace Base5
open Sieve PowerCover PowerRelations Listed
set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

theorem A067529 {n : Nat} (hn : n ≤ 5^20) : Strict 5 n ↔ n ∈ terms :=
  Listed.classify (by decide) (Listed.join (Listed.join (Listed.join (Listed.join (Listed.join (Listed.join (Listed.join (Listed.join (Listed.join (Listed.join (Listed.join (Listed.join (Listed.join (Listed.join (Listed.join (Listed.join (Listed.join (Listed.join (Listed.join Band0.complete Band1.complete) Band2.complete) Band3.complete) Band4.complete) Band5.complete) Band6.complete) Band7.complete) Band8.complete) Band9.complete) Band10.complete) Band11.complete) Band12.complete) Band13.complete) Band14.complete) Band15.complete) Band16.complete) Band17.complete) Band18.complete) Band19.complete) positive hn

theorem relaxed {n : Nat} (hn : n ≤ 5^20) :
    Relaxed 5 n ↔ n ∈ terms ∨ n = 6 := by
  rw [base5_iff, A067529 hn]

#print axioms A067529
#print axioms relaxed
end Base5
