/- From PutnamBench (https://github.com/trishullab/PutnamBench, commit a635813f5edf297d928f9bd5ef8324a26bdde09c), lean4/src/putnam_1994_a4.lean, under the Apache License 2.0. The problem's wording is the MAA's and is left out here; read it at https://github.com/trishullab/PutnamBench/blob/a635813f5edf297d928f9bd5ef8324a26bdde09c/lean4/src/putnam_1994_a4.lean. -/
import Mathlib

open Filter Topology

namespace PutnamBench

theorem putnam_1994_a4 (A B : Matrix (Fin 2) (Fin 2) ℤ)
  (ABinv : Nonempty (Invertible A) ∧
    Nonempty (Invertible (A + B)) ∧
    Nonempty (Invertible (A + 2 * B)) ∧
    Nonempty (Invertible (A + 3 * B)) ∧
    Nonempty (Invertible (A + 4 * B)))
  : Nonempty (Invertible (A + 5 * B)) :=
  sorry

end PutnamBench
