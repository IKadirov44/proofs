/- From PutnamBench (https://github.com/trishullab/PutnamBench, commit a635813f5edf297d928f9bd5ef8324a26bdde09c), lean4/src/putnam_2018_b4.lean, under the Apache License 2.0. The problem's wording is the MAA's and is left out here; read it at https://github.com/trishullab/PutnamBench/blob/a635813f5edf297d928f9bd5ef8324a26bdde09c/lean4/src/putnam_2018_b4.lean. -/
import Mathlib


namespace PutnamBench

theorem putnam_2018_b4 (a : ℝ)
  (x : ℕ → ℝ)
  (hx0 : x 0 = 1)
  (hx12 : x 1 = a ∧ x 2 = a)
  (hxn : ∀ n, x (n + 3) = 2 * (x (n + 2)) * (x (n + 1)) - x n) :
  (∃ n, x n = 0) → (∃ c, c > 0 ∧ Function.Periodic x c) :=
  sorry

end PutnamBench
