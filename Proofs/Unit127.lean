import Statements.PutnamBench.Putnam1979B6

open Set Topology Filter Polynomial MeasureTheory
open PutnamBench

namespace Thsis.Unit127

/-- Unit 127: PutnamBench.putnam_1979_b6 (Putnam 1979 B6). Prove exactly this statement; do not change it. -/
theorem proof (n : ℕ)
(z : Fin n → ℂ)
: (|((∑ i : Fin n, (z i) ^ 2) ^ ((1 : ℂ) / 2)).re| ≤ ∑ i : Fin n, |(z i).re|) := by
  let Z : ℂ := ∑ i : Fin n, (z i) ^ 2
  let w : ℂ := Z ^ ((1 : ℂ) / 2)
  have hw2 : w ^ 2 = Z := by
    by_cases hZ : Z = 0
    · dsimp [w]
      rw [hZ]
      simp
    · dsimp [w]
      rw [sq, ← Complex.cpow_add _ _ hZ]
      norm_num
  have hre : w.re ^ 2 - w.im ^ 2 = ∑ i : Fin n, ((z i).re ^ 2 - (z i).im ^ 2) := by
    have h := congr_arg Complex.re hw2
    have hw_re : (w ^ 2).re = w.re ^ 2 - w.im ^ 2 := by
      rw [sq, Complex.mul_re]; ring
    have hZ_re : Z.re = ∑ i : Fin n, ((z i).re ^ 2 - (z i).im ^ 2) := by
      dsimp [Z]
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [sq, Complex.mul_re]; ring
    linarith
  have him : w.re * w.im = ∑ i : Fin n, (z i).re * (z i).im := by
    have h := congr_arg Complex.im hw2
    have hw_im : (w ^ 2).im = 2 * (w.re * w.im) := by
      rw [sq, Complex.mul_im]; ring
    have hZ_im : Z.im = 2 * ∑ i : Fin n, (z i).re * (z i).im := by
      dsimp [Z]
      rw [Complex.im_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [sq, Complex.mul_im]; ring
    linarith
  let X : ℝ := ∑ i : Fin n, |(z i).re|
  let Sx : ℝ := ∑ i : Fin n, (z i).re ^ 2
  let Sy : ℝ := ∑ i : Fin n, (z i).im ^ 2
  have hX_nonneg : 0 ≤ X := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hSy_nonneg : 0 ≤ Sy := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hSx_le_X2 : Sx ≤ X ^ 2 := by
    have h_eq : Sx = ∑ i : Fin n, |(z i).re| ^ 2 := by
      refine Finset.sum_congr rfl (fun i _ => (sq_abs _).symm)
    rw [h_eq]
    exact Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ => abs_nonneg _)
  have h_diff : w.re ^ 2 - w.im ^ 2 = Sx - Sy := by
    rw [hre, Finset.sum_sub_distrib]
  have h_cs : (w.re * w.im) ^ 2 ≤ Sx * Sy := by
    rw [him]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => (z i).re) (fun i => (z i).im)
  by_contra h_gt
  push Not at h_gt
  have hu2_gt : X ^ 2 < w.re ^ 2 := by
    have h1 : X ^ 2 < |w.re| ^ 2 := sq_lt_sq' (by linarith) h_gt
    rwa [sq_abs] at h1
  have hv2_gt : Sy < w.im ^ 2 := by linarith
  have h_prod_lt : X ^ 2 * Sy < w.re ^ 2 * w.im ^ 2 := by
    nlinarith [sq_nonneg X, hSy_nonneg]
  have h_prod_le : w.re ^ 2 * w.im ^ 2 ≤ X ^ 2 * Sy := by
    calc w.re ^ 2 * w.im ^ 2 = (w.re * w.im) ^ 2 := by ring
      _ ≤ Sx * Sy := h_cs
      _ ≤ X ^ 2 * Sy := mul_le_mul_of_nonneg_right hSx_le_X2 hSy_nonneg
  linarith

end Thsis.Unit127
