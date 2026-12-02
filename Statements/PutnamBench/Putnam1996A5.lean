/- From PutnamBench (https://github.com/trishullab/PutnamBench, commit a635813f5edf297d928f9bd5ef8324a26bdde09c), lean4/src/putnam_1996_a5.lean, under the Apache License 2.0. The problem's wording is the MAA's and is left out here; read it at https://github.com/trishullab/PutnamBench/blob/a635813f5edf297d928f9bd5ef8324a26bdde09c/lean4/src/putnam_1996_a5.lean. -/
import Mathlib

open Function

namespace PutnamBench

theorem putnam_1996_a5 (p : ℕ)
(hpprime : Prime p)
(hpge3 : p > 3)
(k : ℕ)
(hk : k = Nat.floor (2*p/(3 : ℚ)))
: p^2 ∣ ∑ i ∈ Finset.Icc 1 k, Nat.choose p i :=
  sorry

end PutnamBench
