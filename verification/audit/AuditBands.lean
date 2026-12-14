import Segment
open Sieve
#print axioms maskPass
#print axioms keep
#print axioms band0
#print axioms band1
#print axioms band2
#print axioms band3
#print axioms band4
#print axioms band5
#print axioms band6
#print axioms exclude
example : maskOK 3 5 2 19 2 = false := by decide +kernel
example : maskOK 3 5 2 7 2 = true := by decide +kernel
example : maskOK 3 5 2 7 3 = false := by decide +kernel
example : ¬ (2^2 + 5 < 3*3) := by decide
example : 2^2 + 5 < 3*4 := by decide
