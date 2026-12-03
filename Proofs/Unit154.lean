import Statements.PutnamBench.Putnam1989A3

open Complex
open PutnamBench

namespace Thsis.Unit154

/-- Unit 154: PutnamBench.putnam_1989_a3 (Putnam 1989 A3). Prove exactly this statement; do not change it. -/
theorem proof (z : ℂ)
(hz : 11 * z ^ 10 + 10 * I * z ^ 9 + 10 * I * z - 11 = 0)
: (‖z‖ = 1) := by
  have h_eq : z ^ 9 * (11 * z + 10 * I) = 11 - 10 * I * z := by
    linear_combination hz
  have h_norm : ‖z‖ ^ 9 * ‖11 * z + 10 * I‖ = ‖11 - 10 * I * z‖ := by
    have h1 := congr_arg norm h_eq
    simpa only [norm_mul, norm_pow] using h1
  have h_diff_sq : ‖11 * z + 10 * I‖ ^ 2 - ‖11 - 10 * I * z‖ ^ 2 = 21 * (‖z‖ ^ 2 - 1) := by
    have h1 : ‖11 * z + 10 * I‖ ^ 2 = (11 * z.re) ^ 2 + (11 * z.im + 10) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
      ring
    have h2 : ‖11 - 10 * I * z‖ ^ 2 = (11 + 10 * z.im) ^ 2 + (-10 * z.re) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im]
      ring
    have h3 : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    rw [h1, h2, h3]
    ring
  rcases lt_trichotomy ‖z‖ 1 with h_lt | h_eq1 | h_gt
  · exfalso
    have hz_nonneg : 0 ≤ ‖z‖ := norm_nonneg z
    have hz_sq_lt : ‖z‖ ^ 2 < 1 := by nlinarith
    have h_sq_lt : ‖11 * z + 10 * I‖ ^ 2 < ‖11 - 10 * I * z‖ ^ 2 := by linarith
    have h_lt_norm : ‖11 * z + 10 * I‖ < ‖11 - 10 * I * z‖ := by
      nlinarith [norm_nonneg (11 * z + 10 * I), norm_nonneg (11 - 10 * I * z)]
    have h_pow_le : ‖z‖ ^ 9 ≤ 1 := pow_le_one₀ hz_nonneg h_lt.le
    have h_prod_lt : ‖z‖ ^ 9 * ‖11 * z + 10 * I‖ < ‖11 - 10 * I * z‖ := by
      nlinarith [norm_nonneg (11 * z + 10 * I)]
    linarith
  · exact h_eq1
  · exfalso
    have hz_sq_gt : 1 < ‖z‖ ^ 2 := by nlinarith
    have h_sq_gt : ‖11 - 10 * I * z‖ ^ 2 < ‖11 * z + 10 * I‖ ^ 2 := by linarith
    have h_gt_norm : ‖11 - 10 * I * z‖ < ‖11 * z + 10 * I‖ := by
      nlinarith [norm_nonneg (11 * z + 10 * I), norm_nonneg (11 - 10 * I * z)]
    have h_pow_gt : 1 < ‖z‖ ^ 9 := one_lt_pow₀ h_gt (by norm_num)
    have h_prod_gt : ‖11 - 10 * I * z‖ < ‖z‖ ^ 9 * ‖11 * z + 10 * I‖ := by
      nlinarith [norm_nonneg (11 - 10 * I * z)]
    linarith

end Thsis.Unit154
