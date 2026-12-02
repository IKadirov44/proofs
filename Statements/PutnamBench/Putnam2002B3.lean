/- From PutnamBench (https://github.com/trishullab/PutnamBench, commit a635813f5edf297d928f9bd5ef8324a26bdde09c), lean4/src/putnam_2002_b3.lean, under the Apache License 2.0. The problem's wording is the MAA's and is left out here; read it at https://github.com/trishullab/PutnamBench/blob/a635813f5edf297d928f9bd5ef8324a26bdde09c/lean4/src/putnam_2002_b3.lean. -/
import Mathlib

open Nat Set Topology Filter

namespace PutnamBench

theorem putnam_2002_b3 (e : ℝ)
(he : e = Real.exp 1)
(f : ℤ → ℝ)
(hf : f = fun n : ℤ => 1/e - (1 - 1/n)^n)
: ∀ n : ℤ, n > 1 → 1/(2*n*e) < f n ∧ f n < 1/(n*e) :=
  sorry

end PutnamBench
