import Statements.PutnamBench.Putnam1968B4

open Finset Polynomial Topology Filter Metric
open PutnamBench

namespace Thsis.Unit60

/-- Unit 60: PutnamBench.putnam_1968_b4 (Putnam 1968 B4). Prove exactly this statement; do not change it. -/
theorem proof (f : ℝ → ℝ)
(hf : Continuous f ∧ ∃ r : ℝ, Tendsto (fun y => ∫ x in ball 0 y, f x) atTop (𝓝 r))
: ∃ r : ℝ, Tendsto (fun y => ∫ x in (ball 0 y \ ball 0 (1 / y)), f (x - 1/x)) atTop (𝓝 r) ∧ Tendsto (fun y => ∫ x in ball 0 y, f x) atTop (𝓝 r) := by
  rcases hf with ⟨hf_cont, r, hr⟩
  refine ⟨r, ?_, hr⟩
  let φp : ℝ → ℝ := fun u => (u + Real.sqrt (u ^ 2 + 4)) / 2
  let φp' : ℝ → ℝ := fun u => (1 + u / Real.sqrt (u ^ 2 + 4)) / 2
  let φm : ℝ → ℝ := fun u => (u - Real.sqrt (u ^ 2 + 4)) / 2
  let φm' : ℝ → ℝ := fun u => (1 - u / Real.sqrt (u ^ 2 + 4)) / 2
  have hsqrt_pos : ∀ u : ℝ, 0 < Real.sqrt (u ^ 2 + 4) := fun u =>
    Real.sqrt_pos.mpr (by positivity)
  have hsqrt_ne : ∀ u : ℝ, Real.sqrt (u ^ 2 + 4) ≠ 0 := fun u => (hsqrt_pos u).ne'
  have hsqrt_sq : ∀ u : ℝ, Real.sqrt (u ^ 2 + 4) ^ 2 = u ^ 2 + 4 := fun u =>
    Real.sq_sqrt (by positivity)
  have hφp_pos : ∀ u : ℝ, 0 < φp u := by
    intro u
    have hlt : |u| < Real.sqrt (u ^ 2 + 4) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg u) (by linarith)
    have hle : -u ≤ |u| := neg_le_abs u
    dsimp [φp]
    linarith
  have hφm_neg : ∀ u : ℝ, φm u < 0 := by
    intro u
    have hlt : |u| < Real.sqrt (u ^ 2 + 4) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg u) (by linarith)
    have hle : u ≤ |u| := le_abs_self u
    dsimp [φm]
    linarith
  have hφp_inv : ∀ u : ℝ, φp u - 1 / φp u = u := by
    intro u
    have hne : u + Real.sqrt (u ^ 2 + 4) ≠ 0 := by
      have := hφp_pos u
      dsimp [φp] at this
      linarith
    dsimp [φp]
    field_simp [hne]
    nlinarith [hsqrt_sq u]
  have hφm_inv : ∀ u : ℝ, φm u - 1 / φm u = u := by
    intro u
    have hne : u - Real.sqrt (u ^ 2 + 4) ≠ 0 := by
      have := hφm_neg u
      dsimp [φm] at this
      linarith
    dsimp [φm]
    field_simp [hne]
    nlinarith [hsqrt_sq u]
  have hφp_deriv : ∀ u : ℝ, HasDerivAt φp (φp' u) u := by
    intro u
    have h1 : HasDerivAt (fun t : ℝ => t ^ 2 + 4) (2 * u) u := by
      simpa using (hasDerivAt_pow 2 u).add_const 4
    have h2 : HasDerivAt (fun t : ℝ => Real.sqrt (t ^ 2 + 4))
        ((2 * u) / (2 * Real.sqrt (u ^ 2 + 4))) u :=
      h1.sqrt (by positivity)
    have h3 : HasDerivAt (fun t : ℝ => t + Real.sqrt (t ^ 2 + 4))
        (1 + (2 * u) / (2 * Real.sqrt (u ^ 2 + 4))) u :=
      (hasDerivAt_id u).add h2
    simpa [φp, φp', mul_div_mul_left _ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using h3.div_const 2
  have hφm_deriv : ∀ u : ℝ, HasDerivAt φm (φm' u) u := by
    intro u
    have h1 : HasDerivAt (fun t : ℝ => t ^ 2 + 4) (2 * u) u := by
      simpa using (hasDerivAt_pow 2 u).add_const 4
    have h2 : HasDerivAt (fun t : ℝ => Real.sqrt (t ^ 2 + 4))
        ((2 * u) / (2 * Real.sqrt (u ^ 2 + 4))) u :=
      h1.sqrt (by positivity)
    have h3 : HasDerivAt (fun t : ℝ => t - Real.sqrt (t ^ 2 + 4))
        (1 - (2 * u) / (2 * Real.sqrt (u ^ 2 + 4))) u :=
      (hasDerivAt_id u).sub h2
    simpa [φm, φm', mul_div_mul_left _ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using h3.div_const 2
  have hφp'_cont : Continuous φp' := by
    refine Continuous.div_const (continuous_const.add ?_) 2
    exact continuous_id.div (Continuous.sqrt (by fun_prop)) hsqrt_ne
  have hφm'_cont : Continuous φm' := by
    refine Continuous.div_const (continuous_const.sub ?_) 2
    exact continuous_id.div (Continuous.sqrt (by fun_prop)) hsqrt_ne
  have h_eq : ∀ᶠ y in atTop,
      (∫ x in (ball 0 y \ ball 0 (1 / y)), f (x - 1 / x)) = ∫ x in ball 0 (y - 1 / y), f x := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with y hy
    have hy_pos : 0 < y := by linarith
    have hA_pos : 0 < y - 1 / y := by
      rw [sub_pos, div_lt_iff₀ hy_pos]
      nlinarith
    set A := y - 1 / y
    have h_sqrt_A : Real.sqrt (A ^ 2 + 4) = y + 1 / y := by
      have h1 : A ^ 2 + 4 = (y + 1 / y) ^ 2 := by
        dsimp [A]
        field_simp [hy_pos.ne']
        ring
      rw [h1, Real.sqrt_sq (by positivity)]
    have h_sqrt_negA : Real.sqrt ((-A) ^ 2 + 4) = y + 1 / y := by
      rw [neg_sq]; exact h_sqrt_A
    have hφp_negA : φp (-A) = 1 / y := by
      dsimp [φp]; rw [h_sqrt_negA]; dsimp [A]; ring
    have hφp_A : φp A = y := by
      dsimp [φp]; rw [h_sqrt_A]; dsimp [A]; ring
    have hφm_negA : φm (-A) = -y := by
      dsimp [φm]; rw [h_sqrt_negA]; dsimp [A]; ring
    have hφm_A : φm A = -(1 / y) := by
      dsimp [φm]; rw [h_sqrt_A]; dsimp [A]; ring
    have hg_cont : ContinuousOn (fun x : ℝ => f (x - 1 / x)) {x : ℝ | x ≠ 0} :=
      hf_cont.comp_continuousOn (continuousOn_id.sub (continuousOn_const.div continuousOn_id fun _ hx => hx))
    have h_int_p : (∫ x in (1 / y)..y, f (x - 1 / x)) = ∫ u in (-A)..A, f u * φp' u := by
      have h_sub : (φp '' Set.uIcc (-A) A) ⊆ {x : ℝ | x ≠ 0} := by
        rintro _ ⟨u, _, rfl⟩
        exact (hφp_pos u).ne'
      have h_comp := intervalIntegral.integral_comp_mul_deriv'
        (fun u _ => hφp_deriv u) hφp'_cont.continuousOn (hg_cont.mono h_sub)
      rw [hφp_negA, hφp_A] at h_comp
      rw [← h_comp]
      refine intervalIntegral.integral_congr fun u _ => ?_
      simp only [Function.comp_apply, hφp_inv u]
    have h_int_m : (∫ x in (-y)..(-(1 / y)), f (x - 1 / x)) = ∫ u in (-A)..A, f u * φm' u := by
      have h_sub : (φm '' Set.uIcc (-A) A) ⊆ {x : ℝ | x ≠ 0} := by
        rintro _ ⟨u, _, rfl⟩
        exact (hφm_neg u).ne
      have h_comp := intervalIntegral.integral_comp_mul_deriv'
        (fun u _ => hφm_deriv u) hφm'_cont.continuousOn (hg_cont.mono h_sub)
      rw [hφm_negA, hφm_A] at h_comp
      rw [← h_comp]
      refine intervalIntegral.integral_congr fun u _ => ?_
      simp only [Function.comp_apply, hφm_inv u]
    have h_int_A : (∫ x in (-y)..(-(1 / y)), f (x - 1 / x)) + (∫ x in (1 / y)..y, f (x - 1 / x)) =
        ∫ x in ball 0 A, f x := by
      rw [h_int_m, h_int_p]
      have hi1 : IntervalIntegrable (fun u => f u * φm' u) MeasureTheory.volume (-A) A :=
        (hf_cont.mul hφm'_cont).intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun u => f u * φp' u) MeasureTheory.volume (-A) A :=
        (hf_cont.mul hφp'_cont).intervalIntegrable _ _
      rw [← intervalIntegral.integral_add hi1 hi2]
      have h_sum : (fun u => f u * φm' u + f u * φp' u) = f := by
        ext u
        dsimp [φm', φp']
        ring
      rw [h_sum, intervalIntegral.integral_of_le (by linarith), MeasureTheory.integral_Ioc_eq_integral_Ioo]
      rw [Real.ball_eq_Ioo, zero_sub, zero_add]
    rw [← h_int_A]
    let S₁ : Set ℝ := Set.Ioc (-y) (-(1 / y))
    let S₂ : Set ℝ := Set.Ioc (1 / y) y
    let S : Set ℝ := S₁ ∪ S₂
    have h_ae : (ball (0 : ℝ) y \ ball (0 : ℝ) (1 / y) : Set ℝ) =ᵐ[MeasureTheory.volume] S := by
      have h_diff_sub : symmDiff (ball (0 : ℝ) y \ ball (0 : ℝ) (1 / y)) S ⊆
          ({-(1 / y), 1 / y, y} : Set ℝ) := by
        intro x hx
        simp only [S, S₁, S₂, Set.mem_symmDiff, Set.mem_sdiff, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs,
          Set.mem_union, Set.mem_Ioc, abs_lt, not_and, not_lt, Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
        by_contra hne
        push Not at hne
        rcases hne with ⟨h1, h2, h3⟩
        rcases hx with ⟨⟨⟨hxy1, hxy2⟩, hxny⟩, hnot⟩ | ⟨h_in, hnot⟩
        · apply hnot
          rcases le_or_gt x (-(1 / y)) with hle | hgt
          · left; exact ⟨hxy1, hle⟩
          · right
            have hge : 1 / y ≤ x := hxny (by linarith)
            exact ⟨lt_of_le_of_ne hge (Ne.symm h2), hxy2.le⟩
        · rcases h_in with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
          · exact hnot ⟨hx1, by linarith [show 0 < 1 / y by positivity]⟩
              (fun h => absurd h (not_lt_of_ge hx2))
          · exact hnot ⟨by linarith [show 0 < 1 / y by positivity], lt_of_le_of_ne hx2 h3⟩
              (fun _ => hx1.le)
      have h_null : MeasureTheory.volume ({-(1 / y), 1 / y, y} : Set ℝ) = 0 :=
        (by simp : ({-(1 / y), 1 / y, y} : Set ℝ).Finite).measure_zero _
      exact MeasureTheory.measure_symmDiff_eq_zero_iff.mp (MeasureTheory.measure_mono_null h_diff_sub h_null)
    rw [MeasureTheory.setIntegral_congr_set h_ae]
    have h_disj : Disjoint (Set.Ioc (-y) (-(1 / y))) (Set.Ioc (1 / y) y) := by
      rw [Set.disjoint_left]
      intro x hx1 hx2
      have : 0 < 1 / y := by positivity
      linarith [hx1.2, hx2.1]
    have h_int_m_on : MeasureTheory.IntegrableOn (fun x => f (x - 1 / x)) (Set.Ioc (-y) (-(1 / y))) := by
      refine ContinuousOn.integrableOn_Icc (hg_cont.mono ?_) |>.mono_set Set.Ioc_subset_Icc_self
      intro x hx
      simp only [Set.mem_Icc, Set.mem_setOf_eq] at hx ⊢
      have : 0 < 1 / y := by positivity
      linarith [hx.2]
    have h_int_p_on : MeasureTheory.IntegrableOn (fun x => f (x - 1 / x)) (Set.Ioc (1 / y) y) := by
      refine ContinuousOn.integrableOn_Icc (hg_cont.mono ?_) |>.mono_set Set.Ioc_subset_Icc_self
      intro x hx
      simp only [Set.mem_Icc, Set.mem_setOf_eq] at hx ⊢
      have : 0 < 1 / y := by positivity
      linarith [hx.1]
    rw [MeasureTheory.setIntegral_union h_disj measurableSet_Ioc h_int_m_on h_int_p_on]
    rw [intervalIntegral.integral_of_le (by linarith [show 0 < 1 / y by positivity]),
      intervalIntegral.integral_of_le (by linarith [show 0 < 1 / y by positivity])]
  have h_tendsto_A : Tendsto (fun y : ℝ => y - 1 / y) atTop atTop := by
    have h0 : Tendsto (fun y : ℝ => 1 / y) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    simpa [sub_eq_add_neg] using Filter.Tendsto.atTop_add tendsto_id h0.neg
  exact (hr.comp h_tendsto_A).congr' (h_eq.mono fun _ h => h.symm)

end Thsis.Unit60
