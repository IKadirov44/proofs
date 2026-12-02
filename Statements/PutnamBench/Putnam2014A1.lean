/- From PutnamBench (https://github.com/trishullab/PutnamBench, commit a635813f5edf297d928f9bd5ef8324a26bdde09c), lean4/src/putnam_2014_a1.lean, under the Apache License 2.0. The problem's wording is the MAA's and is left out here; read it at https://github.com/trishullab/PutnamBench/blob/a635813f5edf297d928f9bd5ef8324a26bdde09c/lean4/src/putnam_2014_a1.lean. -/
import Mathlib

open Topology Filter

namespace PutnamBench

theorem putnam_2014_a1 (f : ℝ → ℝ)
(hf : ∀ x : ℝ, f x = (1 - x + x ^ 2) * Real.exp x)
(hfdiff : ContDiff ℝ ⊤ f)
(c : ℕ → ℝ)
(hc : ∀ k : ℕ, c k = taylorCoeffWithin f k Set.univ 0)
: ∀ k : ℕ, c k ≠ 0 → ∃ q : ℚ, c k = q ∧ (q.num = 1 ∨ Prime q.num.natAbs) :=
  sorry

end PutnamBench
