import Statements.PutnamBench.Putnam1967B2

open Nat Topology Filter
open PutnamBench

namespace Thsis.Unit50

/-- Unit 50: PutnamBench.putnam_1967_b2 (Putnam 1967 B2). Prove exactly this statement; do not change it. -/
theorem proof (p r A B C α β γ : ℝ)
(prbound : 0 ≤ p ∧ p ≤ 1 ∧ 0 ≤ r ∧ r ≤ 1)
(id1 : ∀ x y : ℝ, (p * x + (1 - p) * y) ^ 2 = A * x ^ 2 + B * x * y + C * y ^ 2)
(id2 : ∀ x y : ℝ, (p * x + (1 - p) * y) * (r * x + (1 - r) * y) = α * x ^ 2 + β * x * y + γ * y ^ 2)
: max (max A B) C ≥ 4 / 9 ∧ max (max α β) γ ≥ 4 / 9 := by
  have hA : A = p ^ 2 := by have := id1 1 0; linarith
  have hC : C = (1 - p) ^ 2 := by have := id1 0 1; linarith
  have hB : B = 2 * p * (1 - p) := by have := id1 1 1; nlinarith
  have hα : α = p * r := by have := id2 1 0; linarith
  have hγ : γ = (1 - p) * (1 - r) := by have := id2 0 1; linarith
  have hβ : β = p * (1 - r) + (1 - p) * r := by have := id2 1 1; nlinarith
  have haux : ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → a + b + c = 1 → 4 * a * c ≤ b ^ 2 →
      max (max a b) c ≥ 4 / 9 := by
    intro a b c ha hb hc hsum hdisc
    by_contra hlt
    push Not at hlt
    have ha' : a < 4 / 9 := lt_of_le_of_lt (le_trans (le_max_left a b) (le_max_left _ c)) hlt
    have hb' : b < 4 / 9 := lt_of_le_of_lt (le_trans (le_max_right a b) (le_max_left _ c)) hlt
    have hc' : c < 4 / 9 := lt_of_le_of_lt (le_max_right _ c) hlt
    have hprod : 0 < (4 / 9 - a) * (4 / 9 - c) := mul_pos (by linarith) (by linarith)
    nlinarith
  constructor
  · apply haux A B C (by rw [hA]; positivity) (by rw [hB]; nlinarith) (by rw [hC]; positivity)
    · rw [hA, hB, hC]; ring
    · rw [hA, hB, hC]; ring_nf; rfl
  · apply haux α β γ (by rw [hα]; nlinarith) (by rw [hβ]; nlinarith) (by rw [hγ]; nlinarith)
    · rw [hα, hβ, hγ]; ring
    · rw [hα, hβ, hγ]; nlinarith [sq_nonneg (p - r)]

end Thsis.Unit50

