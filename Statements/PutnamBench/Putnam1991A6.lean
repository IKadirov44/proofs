/- From PutnamBench (https://github.com/trishullab/PutnamBench, commit a635813f5edf297d928f9bd5ef8324a26bdde09c), lean4/src/putnam_1991_a6.lean, under the Apache License 2.0. The problem's wording is the MAA's and is left out here; read it at https://github.com/trishullab/PutnamBench/blob/a635813f5edf297d928f9bd5ef8324a26bdde09c/lean4/src/putnam_1991_a6.lean. -/
import Mathlib

open Filter Topology

namespace PutnamBench

-- Note: uses (ℕ → ℕ) instead of (Fin r → ℕ) and (Fin s → ℕ)

theorem putnam_1991_a6 (nabsum : ℕ → ℕ × (ℕ → ℕ) → Prop)
  (agt bge bg1 bg2 : ℕ × (ℕ → ℕ) → Prop)
  (A g B: ℕ → ℕ)
  (hnabsum : ∀ᵉ (n ≥ 1) (ab), nabsum n ab ↔
    (ab.1 ≥ 1 ∧ (∀ i < ab.1, ab.2 i > 0) ∧
    (∀ i ≥ ab.1, ab.2 i = 0) ∧ (∑ i : Fin ab.1, ab.2 i) = n))
  (hA : ∀ n ≥ 1, A n = {a | nabsum n a ∧
    (∀ i : Fin (a.1 - 2), a.2 i > a.2 (i + 1) + a.2 (i + 2)) ∧ 1 < a.1 → a.2 (a.1 - 2) > a.2 (a.1 - 1)}.encard)
  (hg : g 0 = 1 ∧ g 1 = 2 ∧ (∀ j ≥ 2, g j = g (j - 1) + g (j - 2) + 1))
  (hB : ∀ n ≥ 1, B n = {b | nabsum n b ∧
    (∀ i : Fin (b.1 - 1), b.2 i ≥ b.2 (i + 1)) ∧
    (∀ i : Fin b.1, ∃ j : ℕ, b.2 i = g j) ∧
    (∃ k : ℕ, b.2 0 = g k ∧ (∀ j ≤ k, ∃ i : Fin b.1, b.2 i = g j))}.encard) :
  ∀ n ≥ 1, (A n) = (B n) :=
  sorry

end PutnamBench
