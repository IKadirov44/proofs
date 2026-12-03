import Statements.PutnamBench.Putnam1968A2

open PutnamBench

namespace Thsis.Unit56

/-- Unit 56: PutnamBench.putnam_1968_a2 (Putnam 1968 A2). Prove exactly this statement; do not change it. -/
theorem proof (a b c d e f : ℤ)
(ε : ℝ)
(hne : a * d ≠ b * c)
(hε : ε > 0)
: ∃ r s : ℚ, (|r * a + s * b - e| : ℝ) ∈ Set.Ioo 0 ε ∧ (|r * c + s * d - f| : ℝ) ∈ Set.Ioo 0 ε := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  let u : ℚ := 1 / ((n : ℚ) + 1)
  have hu_pos : (0 : ℝ) < (u : ℝ) := by
    push_cast [u]
    positivity
  have hu_lt : (u : ℝ) < ε := by
    push_cast [u]
    exact hn
  have hdet : ((a : ℚ) * d - b * c) ≠ 0 := by
    intro h
    apply hne
    exact_mod_cast sub_eq_zero.mp h
  let Δ : ℚ := (a : ℚ) * d - b * c
  let r : ℚ := (d * (e + u) - b * (f + u)) / Δ
  let s : ℚ := (-c * (e + u) + a * (f + u)) / Δ
  refine ⟨r, s, ?_, ?_⟩
  · have h1 : r * a + s * b - e = u := by
      dsimp [r, s, Δ]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, sub_eq_iff_eq_add, div_eq_iff hdet]
      ring
    have h1r : (r : ℝ) * a + s * b - e = u := by exact_mod_cast h1
    rw [h1r, abs_of_pos hu_pos]
    exact ⟨hu_pos, hu_lt⟩
  · have h1 : r * c + s * d - f = u := by
      dsimp [r, s, Δ]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, sub_eq_iff_eq_add, div_eq_iff hdet]
      ring
    have h1r : (r : ℝ) * c + s * d - f = u := by exact_mod_cast h1
    rw [h1r, abs_of_pos hu_pos]
    exact ⟨hu_pos, hu_lt⟩

end Thsis.Unit56
