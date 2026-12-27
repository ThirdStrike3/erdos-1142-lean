import Band118Extension
import PowerCover

namespace Sieve.Band118Extension

theorem exclusionRelaxed {n : Nat} (lo : 2^118 < n)
    (hi : n ≤ 332858182446942452135996847705955364) :
    ¬ PowerRelations.Relaxed 2 n :=
  fun h => exclusion (fun _ _ hp hk ht e => PowerCover.avoid h hp hk ht e) lo hi

theorem exclusionStrict {n : Nat} (lo : 2^118 < n)
    (hi : n ≤ 332858182446942452135996847705955364) :
    ¬ PowerRelations.Strict 2 n :=
  fun h => exclusionRelaxed lo hi ⟨h.1, fun k hk hn => Or.inl (h.2 k hk hn)⟩

#print axioms exclusionRelaxed
#print axioms exclusionStrict

end Sieve.Band118Extension
