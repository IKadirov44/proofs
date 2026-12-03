import Statements.PutnamBench.Putnam1970A2

open Metric Set EuclideanGeometry
open PutnamBench

namespace Thsis.Unit72

/-- Unit 72: PutnamBench.putnam_1970_a2 (Putnam 1970 A2). Prove exactly this statement; do not change it. -/
theorem proof (A B C D E F G : ℝ)
(hle : B^2 - 4*A*C < 0)
: ∃ δ > 0, ¬∃ x y : ℝ, x^2 + y^2 ∈ Set.Ioo 0 (δ^2) ∧
A*x^2 + B*x*y + C*y^2 + D*x^3 + E*x^2*y + F*x*y^2 + G*y^3 = 0 := by
  have hAC : 0 < A * C := by nlinarith [sq_nonneg B]
  have h_pos_or_neg : (0 < A ∧ 0 < C) ∨ (A < 0 ∧ C < 0) := by
    rcases lt_trichotomy A 0 with hA | rfl | hA
    · right; exact ⟨hA, by nlinarith⟩
    · simp at hAC
    · left; exact ⟨hA, by nlinarith⟩
  have h_den : 0 < 4 * (|A| + |C|) := by
    rcases h_pos_or_neg with ⟨hA, hC⟩ | ⟨hA, hC⟩
    · rw [abs_of_pos hA, abs_of_pos hC]; linarith
    · rw [abs_of_neg hA, abs_of_neg hC]; linarith
  let c : ℝ := (4 * A * C - B ^ 2) / (4 * (|A| + |C|))
  have hc : 0 < c := div_pos (by linarith) h_den
  have hQ : ∀ x y : ℝ, c * (x ^ 2 + y ^ 2) ≤ |A * x ^ 2 + B * x * y + C * y ^ 2| := by
    intro x y
    rw [le_abs]
    rcases h_pos_or_neg with ⟨hA, hC⟩ | ⟨hA, hC⟩
    · left
      have h1 : (4 * A * C - B ^ 2) * y ^ 2 ≤ 4 * A * (A * x ^ 2 + B * x * y + C * y ^ 2) := by
        nlinarith [sq_nonneg (2 * A * x + B * y)]
      have h2 : (4 * A * C - B ^ 2) * x ^ 2 ≤ 4 * C * (A * x ^ 2 + B * x * y + C * y ^ 2) := by
        nlinarith [sq_nonneg (2 * C * y + B * x)]
      have h3 : (4 * A * C - B ^ 2) * (x ^ 2 + y ^ 2) ≤ 4 * (A + C) * (A * x ^ 2 + B * x * y + C * y ^ 2) := by
        linarith
      have h_abs : |A| + |C| = A + C := by rw [abs_of_pos hA, abs_of_pos hC]
      rw [div_mul_eq_mul_div, div_le_iff₀ h_den, h_abs]
      linarith
    · right
      have h1 : (4 * A * C - B ^ 2) * y ^ 2 ≤ 4 * (-A) * -(A * x ^ 2 + B * x * y + C * y ^ 2) := by
        nlinarith [sq_nonneg (2 * A * x + B * y)]
      have h2 : (4 * A * C - B ^ 2) * x ^ 2 ≤ 4 * (-C) * -(A * x ^ 2 + B * x * y + C * y ^ 2) := by
        nlinarith [sq_nonneg (2 * C * y + B * x)]
      have h3 : (4 * A * C - B ^ 2) * (x ^ 2 + y ^ 2) ≤ 4 * (-A - C) * -(A * x ^ 2 + B * x * y + C * y ^ 2) := by
        linarith
      have h_abs : |A| + |C| = -A - C := by rw [abs_of_neg hA, abs_of_neg hC]; ring
      rw [div_mul_eq_mul_div, div_le_iff₀ h_den, h_abs]
      linarith
  let M : ℝ := |D| + |E| + |F| + |G| + 1
  have hM : 0 < M := by positivity
  let δ : ℝ := c / (2 * M)
  have hδ : 0 < δ := by positivity
  refine ⟨δ, hδ, ?_⟩
  rintro ⟨x, y, ⟨hpos, hlt⟩, heq⟩
  have hx_lt : |x| < δ := by
    have : x ^ 2 < δ ^ 2 := by linarith [sq_nonneg y]
    exact abs_lt.mpr (abs_lt_of_sq_lt_sq' this hδ.le)
  have hy_lt : |y| < δ := by
    have : y ^ 2 < δ ^ 2 := by linarith [sq_nonneg x]
    exact abs_lt.mpr (abs_lt_of_sq_lt_sq' this hδ.le)
  have hR : |D * x ^ 3 + E * x ^ 2 * y + F * x * y ^ 2 + G * y ^ 3| ≤ (c / 2) * (x ^ 2 + y ^ 2) := by
    have hD : |D * x ^ 3| ≤ |D| * δ * (x ^ 2 + y ^ 2) := by
      have h3 : |D * x ^ 3| = |D| * |x| * x ^ 2 := by
        rw [abs_mul, show x ^ 3 = x * x ^ 2 by ring, abs_mul, abs_sq, mul_assoc]
      calc |D * x ^ 3| = |D| * |x| * x ^ 2 := h3
        _ ≤ |D| * δ * x ^ 2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx_lt.le (abs_nonneg D)) (sq_nonneg x)
        _ ≤ |D| * δ * (x ^ 2 + y ^ 2) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg y)) (by positivity)
    have hE : |E * x ^ 2 * y| ≤ |E| * δ * (x ^ 2 + y ^ 2) := by
      have h3 : |E * x ^ 2 * y| = |E| * |y| * x ^ 2 := by
        rw [abs_mul, abs_mul, abs_sq]; ring
      calc |E * x ^ 2 * y| = |E| * |y| * x ^ 2 := h3
        _ ≤ |E| * δ * x ^ 2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy_lt.le (abs_nonneg E)) (sq_nonneg x)
        _ ≤ |E| * δ * (x ^ 2 + y ^ 2) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg y)) (by positivity)
    have hF : |F * x * y ^ 2| ≤ |F| * δ * (x ^ 2 + y ^ 2) := by
      have h3 : |F * x * y ^ 2| = |F| * |x| * y ^ 2 := by
        rw [abs_mul, abs_mul, abs_sq]
      calc |F * x * y ^ 2| = |F| * |x| * y ^ 2 := h3
        _ ≤ |F| * δ * y ^ 2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx_lt.le (abs_nonneg F)) (sq_nonneg y)
        _ ≤ |F| * δ * (x ^ 2 + y ^ 2) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg x)) (by positivity)
    have hG : |G * y ^ 3| ≤ |G| * δ * (x ^ 2 + y ^ 2) := by
      have h3 : |G * y ^ 3| = |G| * |y| * y ^ 2 := by
        rw [abs_mul, show y ^ 3 = y * y ^ 2 by ring, abs_mul, abs_sq, mul_assoc]
      calc |G * y ^ 3| = |G| * |y| * y ^ 2 := h3
        _ ≤ |G| * δ * y ^ 2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy_lt.le (abs_nonneg G)) (sq_nonneg y)
        _ ≤ |G| * δ * (x ^ 2 + y ^ 2) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg x)) (by positivity)
    have h_tri : |D * x ^ 3 + E * x ^ 2 * y + F * x * y ^ 2 + G * y ^ 3| ≤
        |D * x ^ 3| + |E * x ^ 2 * y| + |F * x * y ^ 2| + |G * y ^ 3| := by
      have t1 := abs_add_le (D * x ^ 3 + E * x ^ 2 * y + F * x * y ^ 2) (G * y ^ 3)
      have t2 := abs_add_le (D * x ^ 3 + E * x ^ 2 * y) (F * x * y ^ 2)
      have t3 := abs_add_le (D * x ^ 3) (E * x ^ 2 * y)
      linarith
    have h_Mδ : (|D| + |E| + |F| + |G|) * δ ≤ c / 2 := by
      have : (|D| + |E| + |F| + |G|) * (c / (2 * M)) ≤ M * (c / (2 * M)) := by
        apply mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have h_eq : M * (c / (2 * M)) = c / 2 := by
        field_simp [hM.ne']
      linarith
    have h_sum : (|D| + |E| + |F| + |G|) * δ * (x ^ 2 + y ^ 2) ≤ (c / 2) * (x ^ 2 + y ^ 2) :=
      mul_le_mul_of_nonneg_right h_Mδ hpos.le
    linarith
  have hQ_eq : A * x ^ 2 + B * x * y + C * y ^ 2 = -(D * x ^ 3 + E * x ^ 2 * y + F * x * y ^ 2 + G * y ^ 3) := by
    linarith
  have h_abs_eq : |A * x ^ 2 + B * x * y + C * y ^ 2| = |D * x ^ 3 + E * x ^ 2 * y + F * x * y ^ 2 + G * y ^ 3| := by
    rw [hQ_eq, abs_neg]
  have hQ_xy := hQ x y
  nlinarith

end Thsis.Unit72
