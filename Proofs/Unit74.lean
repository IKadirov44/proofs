import Statements.PutnamBench.Putnam1970B2

open Metric Set EuclideanGeometry Filter Topology
open PutnamBench

namespace Thsis.Unit74

/-- Unit 74: PutnamBench.putnam_1970_b2 (Putnam 1970 B2). Prove exactly this statement; do not change it. -/
theorem proof (T : ℝ)
(H : Polynomial ℝ)
(hT : T > 0)
(hH : H.degree ≤ 3)
: (H.eval (-T / Real.sqrt 3) + H.eval (T / Real.sqrt 3))/2 = ⨍ t in Set.Icc (-T) T, H.eval t := by
  have hnat : H.natDegree ≤ 3 := Polynomial.natDegree_le_of_degree_le hH
  have hH_sum : H = ∑ i ∈ Finset.range 4, Polynomial.monomial i (H.coeff i) := by
    exact Polynomial.as_sum_range' H 4 (by omega : H.natDegree < 4)
  have h_eval : ∀ t : ℝ, H.eval t =
      H.coeff 0 + H.coeff 1 * t + H.coeff 2 * t ^ 2 + H.coeff 3 * t ^ 3 := by
    intro t
    conv_lhs => rw [hH_sum]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Polynomial.eval_add, Polynomial.eval_monomial]
    ring
  have h_lhs : (H.eval (-T / Real.sqrt 3) + H.eval (T / Real.sqrt 3)) / 2 =
      H.coeff 0 + H.coeff 2 * T ^ 2 / 3 := by
    rw [h_eval, h_eval]
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hne : Real.sqrt 3 ≠ 0 := by positivity
    simp only [div_pow, show (-T) ^ 2 = T ^ 2 by ring, hsq]
    field_simp [hne]
    ring
  have h_vol : (MeasureTheory.volume.real (Set.Icc (-T) T)) = 2 * T := by
    rw [MeasureTheory.measureReal_def, Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith)]
    ring
  have h_int_Icc : (∫ t in Set.Icc (-T) T, H.eval t) =
      ∫ t in (-T)..T, (H.coeff 0 + H.coeff 1 * t + H.coeff 2 * t ^ 2 + H.coeff 3 * t ^ 3) := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
    congr 1
    ext t
    exact h_eval t
  have h_int_val : (∫ t in (-T)..T, (H.coeff 0 + H.coeff 1 * t + H.coeff 2 * t ^ 2 + H.coeff 3 * t ^ 3)) =
      2 * T * (H.coeff 0 + H.coeff 2 * T ^ 2 / 3) := by
    have hi0 : IntervalIntegrable (fun _ : ℝ => H.coeff 0) MeasureTheory.volume (-T) T :=
      intervalIntegrable_const
    have hi1 : IntervalIntegrable (fun t : ℝ => H.coeff 1 * t) MeasureTheory.volume (-T) T :=
      (continuous_const.mul continuous_id).intervalIntegrable (-T) T
    have hi2 : IntervalIntegrable (fun t : ℝ => H.coeff 2 * t ^ 2) MeasureTheory.volume (-T) T :=
      (continuous_const.mul (continuous_pow 2)).intervalIntegrable (-T) T
    have hi3 : IntervalIntegrable (fun t : ℝ => H.coeff 3 * t ^ 3) MeasureTheory.volume (-T) T :=
      (continuous_const.mul (continuous_pow 3)).intervalIntegrable (-T) T
    have h_lin : (∫ t in (-T)..T, H.coeff 1 * t) = 0 := by
      have h_pow1 : (fun t : ℝ => H.coeff 1 * t) = (fun t : ℝ => H.coeff 1 * t ^ 1) := by
        ext t; ring
      rw [h_pow1, intervalIntegral.integral_const_mul, integral_pow]
      ring
    rw [intervalIntegral.integral_add (hi0.add hi1 |>.add hi2) hi3,
      intervalIntegral.integral_add (hi0.add hi1) hi2,
      intervalIntegral.integral_add hi0 hi1, h_lin]
    simp only [intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_pow]
    norm_num
    ring
  rw [h_lhs, MeasureTheory.setAverage_eq, h_vol, h_int_Icc, h_int_val, smul_eq_mul]
  have h2T : 2 * T ≠ 0 := by linarith
  field_simp [h2T]

end Thsis.Unit74
