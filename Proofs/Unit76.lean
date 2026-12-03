import Statements.PutnamBench.Putnam1970B4

open Metric Set EuclideanGeometry Filter Topology
open PutnamBench

namespace Thsis.Unit76

/-- Unit 76: PutnamBench.putnam_1970_b4 (Putnam 1970 B4). Prove exactly this statement; do not change it. -/
theorem proof (x : ℝ → ℝ)
(hdiff : DifferentiableOn ℝ x (Set.Icc 0 1) ∧ DifferentiableOn ℝ (deriv x) (Set.Icc 0 1))
(hx : x 1 - x 0 = 1)
(hv : deriv x 0 = 0 ∧ deriv x 1 = 0)
(hs : ∀ t ∈ Set.Ioo 0 1, |deriv x t| ≤ 3/2)
: ∃ t ∈ Set.Icc 0 1, |(deriv (deriv x)) t| ≥ 9/2 := by
  by_contra hlt
  push Not at hlt
  have hdx_at : ∀ t ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ x t := fun t ht =>
    hdiff.1.differentiableAt (Icc_mem_nhds ht.1 ht.2)
  have hddx_at : ∀ t ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ (deriv x) t := fun t ht =>
    hdiff.2.differentiableAt (Icc_mem_nhds ht.1 ht.2)
  have hv_left : ∀ t ∈ Ioo (0 : ℝ) (1 / 3), deriv x t < 9 / 2 * t := by
    intro t ht
    have hcont : ContinuousOn (deriv x) (Icc 0 t) :=
      hdiff.2.continuousOn.mono (fun u hu => ⟨hu.1, by linarith [hu.2, ht.2]⟩)
    have hdif : DifferentiableOn ℝ (deriv x) (Ioo 0 t) := fun u hu =>
      (hddx_at u ⟨hu.1, by linarith [hu.2, ht.2]⟩).differentiableWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (deriv x) ht.1 hcont hdif
    have hc_Icc : c ∈ Icc (0 : ℝ) 1 := ⟨le_of_lt hc.1, by linarith [hc.2, ht.2]⟩
    have hc_lt : deriv (deriv x) c < 9 / 2 := (abs_lt.mp (hlt c hc_Icc)).2
    rw [hv.1, sub_zero, sub_zero, eq_div_iff (ne_of_gt ht.1)] at hslope
    nlinarith [ht.1]
  have hv_right : ∀ t ∈ Ioo (2 / 3 : ℝ) 1, deriv x t < 9 / 2 * (1 - t) := by
    intro t ht
    have hcont : ContinuousOn (deriv x) (Icc t 1) :=
      hdiff.2.continuousOn.mono (fun u hu => ⟨by linarith [hu.1, ht.1], hu.2⟩)
    have hdif : DifferentiableOn ℝ (deriv x) (Ioo t 1) := fun u hu =>
      (hddx_at u ⟨by linarith [hu.1, ht.1], hu.2⟩).differentiableWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (deriv x) ht.2 hcont hdif
    have hc_Icc : c ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hc.1, ht.1], le_of_lt hc.2⟩
    have hc_gt : -(9 / 2) < deriv (deriv x) c := (abs_lt.mp (hlt c hc_Icc)).1
    rw [hv.2, zero_sub, eq_div_iff (by linarith [ht.2] : (1 - t : ℝ) ≠ 0)] at hslope
    nlinarith [ht.2]
  have hseg1 : x (1 / 3) - x 0 < 1 / 4 := by
    let h₁ : ℝ → ℝ := fun t => 9 / 4 * t ^ 2 - x t
    have h₁_cont : ContinuousOn h₁ (Icc 0 (1 / 3)) := by
      refine ContinuousOn.sub ?_ (hdiff.1.continuousOn.mono (fun u hu => ⟨hu.1, by linarith [hu.2]⟩))
      fun_prop
    have h₁_pos : ∀ t ∈ interior (Icc (0 : ℝ) (1 / 3)), 0 < deriv h₁ t := by
      intro t ht
      rw [interior_Icc] at ht
      have hd_poly : HasDerivAt (fun u : ℝ => 9 / 4 * u ^ 2) (9 / 2 * t) t := by
        refine ((hasDerivAt_pow 2 t).const_mul (9 / 4 : ℝ)).congr_deriv ?_
        ring
      have hd_x : HasDerivAt x (deriv x t) t :=
        (hdx_at t ⟨ht.1, by linarith [ht.2]⟩).hasDerivAt
      have hd_h₁ : HasDerivAt h₁ (9 / 2 * t - deriv x t) t := hd_poly.sub hd_x
      rw [hd_h₁.deriv]
      linarith [hv_left t ht]
    have hmono := strictMonoOn_of_deriv_pos (convex_Icc (0 : ℝ) (1 / 3)) h₁_cont h₁_pos
    have hlt1 := hmono (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < 1 / 3)
    dsimp [h₁] at hlt1
    linarith
  have hseg2 : x (2 / 3) - x (1 / 3) ≤ 1 / 2 := by
    have hcont : ContinuousOn x (Icc (1 / 3) (2 / 3)) :=
      hdiff.1.continuousOn.mono (fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩)
    have hdif : DifferentiableOn ℝ x (Ioo (1 / 3) (2 / 3)) := fun u hu =>
      (hdx_at u ⟨by linarith [hu.1], by linarith [hu.2]⟩).differentiableWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope x (by norm_num : (1 / 3 : ℝ) < 2 / 3) hcont hdif
    have hc_Ioo : c ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hc.1], by linarith [hc.2]⟩
    have hc_le : deriv x c ≤ 3 / 2 := (abs_le.mp (hs c hc_Ioo)).2
    rw [eq_div_iff (by norm_num : (2 / 3 - 1 / 3 : ℝ) ≠ 0)] at hslope
    linarith
  have hseg3 : x 1 - x (2 / 3) < 1 / 4 := by
    let h₃ : ℝ → ℝ := fun t => -(9 / 4) * (1 - t) ^ 2 - x t
    have h₃_cont : ContinuousOn h₃ (Icc (2 / 3) 1) := by
      refine ContinuousOn.sub ?_ (hdiff.1.continuousOn.mono (fun u hu => ⟨by linarith [hu.1], hu.2⟩))
      fun_prop
    have h₃_pos : ∀ t ∈ interior (Icc (2 / 3 : ℝ) 1), 0 < deriv h₃ t := by
      intro t ht
      rw [interior_Icc] at ht
      have hd_poly : HasDerivAt (fun u : ℝ => -(9 / 4) * (1 - u) ^ 2) (9 / 2 * (1 - t)) t := by
        have h1 : HasDerivAt (fun u : ℝ => 1 - u) (-1) t :=
          (hasDerivAt_id t).const_sub (1 : ℝ)
        refine ((h1.pow 2).const_mul (-(9 / 4) : ℝ)).congr_deriv ?_
        ring
      have hd_x : HasDerivAt x (deriv x t) t :=
        (hdx_at t ⟨by linarith [ht.1], ht.2⟩).hasDerivAt
      have hd_h₃ : HasDerivAt h₃ (9 / 2 * (1 - t) - deriv x t) t := hd_poly.sub hd_x
      rw [hd_h₃.deriv]
      linarith [hv_right t ht]
    have hmono := strictMonoOn_of_deriv_pos (convex_Icc (2 / 3 : ℝ) 1) h₃_cont h₃_pos
    have hlt3 := hmono (by norm_num) (by norm_num) (by norm_num : (2 / 3 : ℝ) < 1)
    dsimp [h₃] at hlt3
    linarith
  linarith

end Thsis.Unit76
