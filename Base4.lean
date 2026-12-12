import Base4To15
import Base4To16
import Base4To17
import Base4To18
namespace Base4
open Sieve PowerCover PowerRelations Listed
set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

theorem A100348 {n : Nat} (hn : n ≤ 4^18) : Strict 4 n ↔ n ∈ terms :=
  Listed.classify (by decide) (Listed.join (Listed.join (Listed.join (Listed.join (Listed.join (Listed.join (Listed.join (Listed.join (Listed.join (Listed.join (Listed.join (Listed.join (Listed.join (Listed.join (Listed.join (Listed.join (Listed.join Band0.complete Band1.complete) Band2.complete) Band3.complete) Band4.complete) Band5.complete) Band6.complete) Band7.complete) Band8.complete) Band9.complete) Band10.complete) Band11.complete) Band12.complete) Band13.complete) Band14.complete) Band15.complete) Band16.complete) Band17.complete) positive hn

theorem A067528 {n : Nat} (hn : n ≤ 4^18) :
    Relaxed 4 n ↔ n ∈ terms ∨ n = 5 ∨ n = 17 := by
  rw [A067528_iff, A100348 hn]

#print axioms A100348
#print axioms A067528
end Base4
