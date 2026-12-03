import Statements.PutnamBench.Putnam1993A5

open PutnamBench

namespace Thsis.Unit169

/-- Unit 169: PutnamBench.putnam_1993_a5 (Putnam 1993 A5). Prove exactly this statement; do not change it. -/
theorem proof : ¬Irrational ((∫ x in Set.Ioo (-100) (-10), (((x ^ 2 - x) / (x ^ 3 - 3 * x + 1)) ^ 2)) + (∫ x in Set.Ioo (1 / 101) (1 / 11), (((x ^ 2 - x) / (x ^ 3 - 3 * x + 1)) ^ 2)) + (∫ x in Set.Ioo (101 / 100) (11 / 10), (((x ^ 2 - x) / (x ^ 3 - 3 * x + 1)) ^ 2))) := by
  let g : ℝ → ℝ := fun x => ((x ^ 2 - x) / (x ^ 3 - 3 * x + 1)) ^ 2
  have hden0 : ∀ x ∈ Set.Icc (-100 : ℝ) (-10), x ^ 3 - 3 * x + 1 ≠ 0 := by
    intro x hx
    have h1 : x ≤ -10 := hx.2
    have h2 : x ^ 2 - 3 ≥ 97 := by nlinarith
    have h3 : x * (x ^ 2 - 3) + 1 ≤ -969 := by nlinarith
    linarith [show x ^ 3 - 3 * x + 1 = x * (x ^ 2 - 3) + 1 by ring]
  have hden1 : ∀ u ∈ Set.Icc (1 / 101 : ℝ) (1 / 11), u ^ 3 - 3 * u + 1 ≠ 0 := by
    intro u hu
    have h1 : 0 ≤ u ^ 3 := pow_nonneg (by linarith [hu.1]) 3
    linarith [hu.2]
  have hden2 : ∀ u ∈ Set.Icc (101 / 100 : ℝ) (11 / 10), u ^ 3 - 3 * u + 1 ≠ 0 := by
    intro u hu
    have h1 : u ^ 3 ≤ (11 / 10 : ℝ) ^ 3 := pow_le_pow_left₀ (by linarith [hu.1]) hu.2 3
    linarith [hu.1]
  have hg0_cont : ContinuousOn g (Set.Icc (-100) (-10)) := by
    refine ContinuousOn.pow ?_ 2
    exact ContinuousOn.div (by fun_prop) (by fun_prop) hden0
  have hg1_cont : ContinuousOn g (Set.Icc (1 / 101) (1 / 11)) := by
    refine ContinuousOn.pow ?_ 2
    exact ContinuousOn.div (by fun_prop) (by fun_prop) hden1
  have hg2_cont : ContinuousOn g (Set.Icc (101 / 100) (11 / 10)) := by
    refine ContinuousOn.pow ?_ 2
    exact ContinuousOn.div (by fun_prop) (by fun_prop) hden2
  have hI1 : (∫ x in Set.Ioo (-100 : ℝ) (-10), g x) = ∫ x in (-100 : ℝ)..(-10), g x := by
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num)]
  have hI2 : (∫ x in Set.Ioo (1 / 101 : ℝ) (1 / 11), g x) =
      ∫ x in (-100 : ℝ)..(-10), x ^ 2 / (x ^ 3 - 3 * x + 1) ^ 2 := by
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num)]
    let T₁ : ℝ → ℝ := fun x => 1 / (1 - x)
    let T₁' : ℝ → ℝ := fun x => 1 / (1 - x) ^ 2
    have hT₁_deriv : ∀ x ∈ Set.uIcc (-100 : ℝ) (-10), HasDerivAt T₁ (T₁' x) x := by
      intro x hx
      rw [Set.uIcc_of_le (by norm_num)] at hx
      have hne : 1 - x ≠ 0 := by linarith [hx.2]
      have hd1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) x :=
        ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).congr_deriv (by norm_num)
      exact ((hasDerivAt_const x (1 : ℝ)).div hd1 hne).congr_deriv (by dsimp only [T₁']; ring)
    have hT₁'_cont : ContinuousOn T₁' (Set.uIcc (-100 : ℝ) (-10)) := by
      rw [Set.uIcc_of_le (by norm_num)]
      exact ContinuousOn.div continuousOn_const (by fun_prop) fun x hx => by
        have : 1 - x ≠ 0 := by linarith [hx.2]
        positivity
    have hT₁_img : T₁ '' Set.Icc (-100) (-10) ⊆ Set.Icc (1 / 101) (1 / 11) := by
      rintro u ⟨x, hx, rfl⟩
      have h1x_lo : 11 ≤ 1 - x := by linarith [hx.2]
      have h1x_hi : 1 - x ≤ 101 := by linarith [hx.1]
      constructor
      · exact one_div_le_one_div_of_le (by linarith) h1x_hi
      · exact one_div_le_one_div_of_le (by norm_num) h1x_lo
    have hcomp := intervalIntegral.integral_comp_mul_deriv' hT₁_deriv hT₁'_cont
      (hg1_cont.mono (by rw [Set.uIcc_of_le (by norm_num)]; exact hT₁_img))
    have hT₁_a : T₁ (-100) = 1 / 101 := by norm_num [T₁]
    have hT₁_b : T₁ (-10) = 1 / 11 := by norm_num [T₁]
    rw [hT₁_a, hT₁_b] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le (by norm_num)] at hx
    have h1x : 1 - x ≠ 0 := by linarith [hx.2]
    have hden : x ^ 3 - 3 * x + 1 ≠ 0 := hden0 x hx
    have hTden : (T₁ x) ^ 3 - 3 * (T₁ x) + 1 ≠ 0 :=
      (hg1_cont.mono hT₁_img |> fun _ => hden1 (T₁ x) (hT₁_img ⟨x, hx, rfl⟩))
    dsimp only [Function.comp_def, g, T₁, T₁']
    field_simp [h1x, hden, hTden]
    ring
  have hI3 : (∫ x in Set.Ioo (101 / 100 : ℝ) (11 / 10), g x) =
      ∫ x in (-100 : ℝ)..(-10), (1 - x) ^ 2 / (x ^ 3 - 3 * x + 1) ^ 2 := by
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num)]
    let T₂ : ℝ → ℝ := fun x => (x - 1) / x
    let T₂' : ℝ → ℝ := fun x => 1 / x ^ 2
    have hT₂_deriv : ∀ x ∈ Set.uIcc (-100 : ℝ) (-10), HasDerivAt T₂ (T₂' x) x := by
      intro x hx
      rw [Set.uIcc_of_le (by norm_num)] at hx
      have hne : x ≠ 0 := by linarith [hx.2]
      have hd1 : HasDerivAt (fun x : ℝ => x - 1) 1 x :=
        ((hasDerivAt_id x).sub (hasDerivAt_const x (1 : ℝ))).congr_deriv (by norm_num)
      exact (hd1.div (hasDerivAt_id x) hne).congr_deriv (by dsimp only [T₂', id]; ring)
    have hT₂'_cont : ContinuousOn T₂' (Set.uIcc (-100 : ℝ) (-10)) := by
      rw [Set.uIcc_of_le (by norm_num)]
      exact ContinuousOn.div continuousOn_const (by fun_prop) fun x hx => by
        have : x ≠ 0 := by linarith [hx.2]
        positivity
    have hT₂_img : T₂ '' Set.Icc (-100) (-10) ⊆ Set.Icc (101 / 100) (11 / 10) := by
      rintro u ⟨x, hx, rfl⟩
      have hx_pos : 0 < -x := by linarith [hx.2]
      have hx_lo : -100 ≤ x := hx.1
      have hx_hi : x ≤ -10 := hx.2
      dsimp only [T₂]
      rw [show (x - 1) / x = (1 - x) / (-x) by
        have hx0 : x ≠ 0 := by linarith
        field_simp [hx0]
        ring]
      constructor
      · rw [div_le_div_iff₀ (by norm_num) hx_pos]
        linarith
      · rw [div_le_div_iff₀ hx_pos (by norm_num)]
        linarith
    have hcomp := intervalIntegral.integral_comp_mul_deriv' hT₂_deriv hT₂'_cont
      (hg2_cont.mono (by rw [Set.uIcc_of_le (by norm_num)]; exact hT₂_img))
    have hT₂_a : T₂ (-100) = 101 / 100 := by norm_num [T₂]
    have hT₂_b : T₂ (-10) = 11 / 10 := by norm_num [T₂]
    rw [hT₂_a, hT₂_b] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le (by norm_num)] at hx
    have hx0 : x ≠ 0 := by linarith [hx.2]
    have hden : x ^ 3 - 3 * x + 1 ≠ 0 := hden0 x hx
    have hTden : (T₂ x) ^ 3 - 3 * (T₂ x) + 1 ≠ 0 := hden2 (T₂ x) (hT₂_img ⟨x, hx, rfl⟩)
    dsimp only [Function.comp_def, g, T₂, T₂']
    field_simp [hx0, hden, hTden]
    ring
  have hint0 : IntervalIntegrable g MeasureTheory.volume (-100) (-10) :=
    hg0_cont.intervalIntegrable_of_Icc (by norm_num)
  have hint1 : IntervalIntegrable (fun x : ℝ => x ^ 2 / (x ^ 3 - 3 * x + 1) ^ 2)
      MeasureTheory.volume (-100) (-10) := by
    refine ContinuousOn.intervalIntegrable_of_Icc (by norm_num) ?_
    exact ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx => pow_ne_zero 2 (hden0 x hx)
  have hint2 : IntervalIntegrable (fun x : ℝ => (1 - x) ^ 2 / (x ^ 3 - 3 * x + 1) ^ 2)
      MeasureTheory.volume (-100) (-10) := by
    refine ContinuousOn.intervalIntegrable_of_Icc (by norm_num) ?_
    exact ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx => pow_ne_zero 2 (hden0 x hx)
  have hint3 : IntervalIntegrable (fun x : ℝ => (x ^ 2 - x + 1) ^ 2 / (x ^ 3 - 3 * x + 1) ^ 2)
      MeasureTheory.volume (-100) (-10) := by
    refine ContinuousOn.intervalIntegrable_of_Icc (by norm_num) ?_
    exact ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx => pow_ne_zero 2 (hden0 x hx)
  let F : ℝ → ℝ := fun x => (x - x ^ 2) / (x ^ 3 - 3 * x + 1)
  have hF_deriv : ∀ x ∈ Set.uIcc (-100 : ℝ) (-10),
      HasDerivAt F ((x ^ 2 - x + 1) ^ 2 / (x ^ 3 - 3 * x + 1) ^ 2) x := by
    intro x hx
    rw [Set.uIcc_of_le (by norm_num)] at hx
    have hden : x ^ 3 - 3 * x + 1 ≠ 0 := hden0 x hx
    have hd1 : HasDerivAt (fun x : ℝ => x - x ^ 2) (1 - 2 * x) x :=
      (hasDerivAt_id x).sub ((hasDerivAt_pow 2 x).congr_deriv (by ring))
    have hd2 : HasDerivAt (fun x : ℝ => x ^ 3 - 3 * x + 1) (3 * x ^ 2 - 3) x := by
      have h3 : HasDerivAt (fun x : ℝ => x ^ 3) (3 * x ^ 2) x :=
        (hasDerivAt_pow 3 x).congr_deriv (by norm_num)
      have h3x : HasDerivAt (fun x : ℝ => 3 * x) 3 x :=
        ((hasDerivAt_id x).const_mul 3).congr_deriv (by ring)
      exact ((h3.sub h3x).add (hasDerivAt_const x 1)).congr_deriv (by ring)
    exact (hd1.div hd2 hden).congr_deriv (by ring)
  have hsum_eq : (∫ x in Set.Ioo (-100 : ℝ) (-10), g x) +
      (∫ x in Set.Ioo (1 / 101 : ℝ) (1 / 11), g x) +
      (∫ x in Set.Ioo (101 / 100 : ℝ) (11 / 10), g x) = F (-10) - F (-100) := by
    rw [hI1, hI2, hI3, ← intervalIntegral.integral_add hint0 hint1,
      ← intervalIntegral.integral_add (hint0.add hint1) hint2]
    have hcongr : (∫ x in (-100 : ℝ)..(-10), g x + x ^ 2 / (x ^ 3 - 3 * x + 1) ^ 2 +
        (1 - x) ^ 2 / (x ^ 3 - 3 * x + 1) ^ 2) =
        ∫ x in (-100 : ℝ)..(-10), (x ^ 2 - x + 1) ^ 2 / (x ^ 3 - 3 * x + 1) ^ 2 := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le (by norm_num)] at hx
      have hden : x ^ 3 - 3 * x + 1 ≠ 0 := hden0 x hx
      dsimp only [g]
      field_simp [hden]
      ring
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hint3]
  have hrat : F (-10) - F (-100) =
      ((((-10 : ℚ) - (-10) ^ 2) / ((-10) ^ 3 - 3 * (-10) + 1) -
        ((-100 : ℚ) - (-100) ^ 2) / ((-100) ^ 3 - 3 * (-100) + 1) : ℚ) : ℝ) := by
    dsimp only [F]
    push_cast
    ring
  change ¬Irrational ((∫ x in Set.Ioo (-100 : ℝ) (-10), g x) +
    (∫ x in Set.Ioo (1 / 101 : ℝ) (1 / 11), g x) +
    (∫ x in Set.Ioo (101 / 100 : ℝ) (11 / 10), g x))
  rw [hsum_eq, hrat]
  exact Rat.not_irrational _

end Thsis.Unit169

