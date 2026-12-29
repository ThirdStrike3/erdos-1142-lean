import Std

namespace ModularCovers.Sieve

abbrev OptionRow := Nat × Nat
abbrev Rule := Nat × Nat × List OptionRow

def priority : List Nat :=
  [3,4,5,6,7,9,11,12,13,15,17,18,19,21,23,25,27,29,31,33]

def select (m n : Nat) : List Nat :=
  let xs := priority.filter (m.testBit ·)
  if n ≤ xs.length then xs.take n
  else ((List.range' 3 48).filter fun j =>
    m.testBit j && !(j == 30 && m.testBit 6)).take n

def hasPair (rs : List Rule) (i j : Nat) : Bool :=
  rs.any fun r => i == r.1 && j == r.2.1

def options (rs : List Rule) (js : List Nat) : List OptionRow :=
  ((rs.filter fun r => js.contains r.1 && js.contains r.2.1).flatMap
    fun r => r.2.2).eraseDups

def reduceMask (m v : Nat) := m ^^^ (m &&& v)

def run (rs : List Rule) (codes : List Nat) :
    Nat → Nat → List Nat → List (List Nat) → Bool
  | 0, m, _, _ => codes.any (m.testBit ·)
  | n+1, m, used, live =>
    let js := select m (n+2)
    decide (js.length = n+2 ∧ (∀ j ∈ js, j ≤ 180 ∧ j ∈ codes ∧ m.testBit j = true) ∧
      js.Pairwise (fun i j => hasPair rs i j = true)) &&
    (options rs js).all fun z =>
      used.contains z.1 ||
      (let next := live.filter fun a => !a.contains z.1
       next.isEmpty || run rs codes n (reduceMask m z.2) (z.1::used) next)

end ModularCovers.Sieve
