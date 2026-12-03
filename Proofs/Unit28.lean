import Statements.PutnamBench.Putnam1965A6

open EuclideanGeometry Topology Filter Complex
open PutnamBench

namespace Thsis.Unit28

/-- Unit 28: PutnamBench.putnam_1965_a6 (Putnam 1965 A6). Prove exactly this statement; do not change it. -/
theorem proof (u v m : ℝ)
    (hu : 0 < u)
    (hv : 0 < v)
    (hm : 1 < m) :
    (∃ᵉ (x > 0) (y > 0),
      u * x + v * y = 1 ∧
      x ^ m + y ^ m = 1 ∧
      u = x ^ (m - 1) ∧
      v = y ^ (m - 1)) ↔
    ∃ n, u ^ n + v ^ n = 1 ∧ m⁻¹ + n⁻¹ = 1 := by
  have hm0 : m ≠ 0 := by linarith
  have hm1 : m - 1 ≠ 0 := by linarith
  constructor
  · rintro ⟨x, hx, y, hy, _, hxy_m, rfl, rfl⟩
    refine ⟨m / (m - 1), ?_, ?_⟩
    · rw [← Real.rpow_mul hx.le, ← Real.rpow_mul hy.le]
      have hmul : (m - 1) * (m / (m - 1)) = m := by field_simp
      rw [hmul]
      exact hxy_m
    · field_simp
      ring
  · rintro ⟨n, hunv, hmn⟩
    have hn_inv : n⁻¹ = (m - 1) / m := by
      have h1 : n⁻¹ = 1 - m⁻¹ := by linarith
      rw [h1]
      field_simp
    have hn_inv_ne : n⁻¹ ≠ 0 := by
      rw [hn_inv]
      exact div_ne_zero hm1 hm0
    have hn : n = m / (m - 1) := by
      rw [← inv_inv n, hn_inv, inv_div]
    refine ⟨u ^ (1 / (m - 1)), Real.rpow_pos_of_pos hu _, v ^ (1 / (m - 1)),
      Real.rpow_pos_of_pos hv _, ?_, ?_, ?_, ?_⟩
    · have h1 : (1 : ℝ) + 1 / (m - 1) = n := by
        rw [hn]
        field_simp
        ring
      have hu_mul : u * u ^ (1 / (m - 1)) = u ^ n := by
        conv_lhs => lhs; rw [← Real.rpow_one u]
        rw [← Real.rpow_add hu, h1]
      have hv_mul : v * v ^ (1 / (m - 1)) = v ^ n := by
        conv_lhs => lhs; rw [← Real.rpow_one v]
        rw [← Real.rpow_add hv, h1]
      rw [hu_mul, hv_mul]
      exact hunv
    · rw [← Real.rpow_mul hu.le, ← Real.rpow_mul hv.le]
      have hmul : 1 / (m - 1) * m = n := by
        rw [hn]
        ring
      rw [hmul]
      exact hunv
    · rw [← Real.rpow_mul hu.le]
      have hmul : 1 / (m - 1) * (m - 1) = 1 := by field_simp
      rw [hmul, Real.rpow_one]
    · rw [← Real.rpow_mul hv.le]
      have hmul : 1 / (m - 1) * (m - 1) = 1 := by field_simp
      rw [hmul, Real.rpow_one]

end Thsis.Unit28
