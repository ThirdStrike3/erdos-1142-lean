import Std

namespace ModularCovers.Transversal
abbrev Edges := List (List Nat)

def shortest (es : Edges) : List Nat :=
  es.foldl (fun a b => if b.length < a.length then b else a) (es.headD [])

def pack : Nat → Edges → Bool
  | 0, es => !es.isEmpty
  | k+1, es =>
    let e := shortest es
    es.contains e && pack k (es.filter fun r => !(r.any fun p => e.contains p))

/-- Branching heuristic. Correctness does not depend on the choice. -/
def pivot (es : Edges) : Nat := Id.run do
  let mut counts := Array.replicate 1200 0
  let mut best := 0
  let mut score := 0
  for e in es do
    if let [p] := e then return p
    for p in e do
      let n := counts[p]?.getD 0 + 1
      counts := counts.setIfInBounds p n
      if n > score then
        best := p
        score := n
  return best

def verify (answers : Edges) : Nat → Nat → Edges → List Nat → Bool
  | 0, _, _, _ => false
  | fuel+1, k, es, chosen =>
    if es.isEmpty then answers.any fun a => a.all fun p => chosen.contains p
    else if k == 0 || es.contains [] || pack k es then true
    else
      let p := pivot es
      verify answers fuel (k-1) (es.filter fun e => !e.contains p) (p::chosen) &&
      verify answers fuel k (es.map fun e => e.filter fun q => q != p) chosen

end ModularCovers.Transversal
