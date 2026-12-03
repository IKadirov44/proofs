import Statements.PutnamBench.Putnam1974B2

open Set Nat Polynomial Filter Topology
open PutnamBench

namespace Thsis.Unit101

/-- Unit 101: PutnamBench.putnam_1974_b2 (Putnam 1974 B2). Prove exactly this statement; do not change it. -/
theorem proof (y : ℝ → ℝ)
(ycontdiff : ContDiff ℝ 1 y)
(limy : Tendsto (fun x : ℝ => (deriv y x)^2 + (y x)^3) atTop (𝓝 0))
: Tendsto y atTop (𝓝 0) ∧ Tendsto (deriv y) atTop (𝓝 0) := by
  have hy_diff : Differentiable ℝ y := ycontdiff.differentiable (by norm_num)
  have hy_cont : Continuous y := hy_diff.continuous
  have hdy_cont : Continuous (deriv y) := ycontdiff.continuous_deriv le_rfl
  have hy_lim : Tendsto y atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have h_upper : ∃ X1 : ℝ, ∀ x ≥ X1, y x < ε := by
      have hlim_lt : ∀ᶠ x in atTop, (deriv y x) ^ 2 + (y x) ^ 3 < ε ^ 3 :=
        limy (Iio_mem_nhds (pow_pos hε 3))
      rw [eventually_atTop] at hlim_lt
      obtain ⟨X1, hX1⟩ := hlim_lt
      refine ⟨X1, fun x hx => ?_⟩
      have h1 : (y x) ^ 3 < ε ^ 3 := by nlinarith [sq_nonneg (deriv y x), hX1 x hx]
      by_contra h_ge
      push_neg at h_ge
      have h2 : ε ^ 3 ≤ (y x) ^ 3 := pow_le_pow_left₀ hε.le h_ge 3
      linarith
    have h_lower : ∃ X2 : ℝ, ∀ x ≥ X2, -(ε / 2) ≤ y x := by
      by_contra h_not
      push Not at h_not
      obtain ⟨X0, hX0⟩ := (Metric.tendsto_atTop.mp limy) ((ε / 2) ^ 3 / 2) (by positivity)
      have hX0' : ∀ x ≥ X0, |(deriv y x) ^ 2 + (y x) ^ 3| < (ε / 2) ^ 3 / 2 := fun x hx => by
        simpa [Real.dist_eq] using hX0 x hx
      have h_blowup : ∀ x₀ ≥ X0, y x₀ ≤ -(ε / 2) → deriv y x₀ < 0 → False := by
        intro x₀ hx₀ hy₀ hdy₀
        let S : Set ℝ := {x : ℝ | x₀ ≤ x ∧ (-(ε / 2) < y x ∨ 0 ≤ deriv y x)}
        have h_all : ∀ x ≥ x₀, y x ≤ -(ε / 2) ∧ deriv y x < 0 := by
          by_contra h_not_all
          push Not at h_not_all
          have hS_ne : S.Nonempty := by
            obtain ⟨x, hx, hbad⟩ := h_not_all
            refine ⟨x, hx, ?_⟩
            by_cases hyx : -(ε / 2) < y x
            · exact Or.inl hyx
            · push Not at hyx
              exact Or.inr (hbad hyx)
          have hS_bdd : BddBelow S := ⟨x₀, fun _ hs => hs.1⟩
          let x₁ := sInf S
          have hx₀_le_x₁ : x₀ ≤ x₁ := le_csInf hS_ne (fun _ hs => hs.1)
          have h_before : ∀ x ∈ Ico x₀ x₁, y x ≤ -(ε / 2) ∧ deriv y x < 0 := by
            intro x hx
            have hx_not : x ∉ S := fun hxs => not_le_of_gt hx.2 (csInf_le hS_bdd hxs)
            simp only [S, mem_setOf_eq, not_and, not_or, not_lt, not_le] at hx_not
            exact hx_not hx.1
          have hx₁_le : y x₁ ≤ -(ε / 2) ∧ deriv y x₁ ≤ 0 := by
            by_cases h_eq : x₀ = x₁
            · rw [← h_eq]; exact ⟨hy₀, hdy₀.le⟩
            · have hlt : x₀ < x₁ := lt_of_le_of_ne hx₀_le_x₁ h_eq
              have h_tend_y : Tendsto y (𝓝[<] x₁) (𝓝 (y x₁)) :=
                hy_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
              have h_tend_dy : Tendsto (deriv y) (𝓝[<] x₁) (𝓝 (deriv y x₁)) :=
                hdy_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
              have h_ev : ∀ᶠ x in 𝓝[<] x₁, y x ≤ -(ε / 2) ∧ deriv y x ≤ 0 := by
                have h_mem : Ioo x₀ x₁ ∈ 𝓝[<] x₁ := Ioo_mem_nhdsLT hlt
                filter_upwards [h_mem] with x hx
                have hxb := h_before x ⟨hx.1.le, hx.2⟩
                exact ⟨hxb.1, hxb.2.le⟩
              exact ⟨le_of_tendsto h_tend_y (h_ev.mono fun _ h => h.1),
                le_of_tendsto h_tend_dy (h_ev.mono fun _ h => h.2)⟩
          have hx₁_ge_X0 : X0 ≤ x₁ := le_trans hx₀ hx₀_le_x₁
          have h_abs1 := (abs_lt.mp (hX0' x₁ hx₁_ge_X0)).1
          have hy1_cube : (y x₁) ^ 3 ≤ -(ε / 2) ^ 3 := by
            have : y x₁ ≤ -(ε / 2) := hx₁_le.1
            nlinarith [sq_nonneg (y x₁ + ε / 2), sq_nonneg (y x₁), sq_nonneg (ε / 2)]
          have hdy1_sq : (ε / 2) ^ 3 / 2 < (deriv y x₁) ^ 2 := by linarith
          have hdy1_ne : deriv y x₁ ≠ 0 := by
            intro h0; rw [h0] at hdy1_sq; linarith [pow_pos (half_pos hε) 3]
          have hdy1_lt : deriv y x₁ < 0 := lt_of_le_of_ne hx₁_le.2 hdy1_ne
          have h_ev_neg : ∀ᶠ x in 𝓝 x₁, deriv y x < 0 :=
            hdy_cont.continuousAt.tendsto (Iio_mem_nhds hdy1_lt)
          rw [Metric.eventually_nhds_iff] at h_ev_neg
          obtain ⟨η, hη_pos, hη⟩ := h_ev_neg
          have h_in_int : ∀ x ∈ Ico x₁ (x₁ + η), y x ≤ -(ε / 2) ∧ deriv y x < 0 := by
            intro x hx
            have hdx : deriv y x < 0 := hη (by
              rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1)]
              linarith [hx.2])
            refine ⟨?_, hdx⟩
            by_cases h_eq : x₁ = x
            · rw [← h_eq]; exact hx₁_le.1
            · have hlt : x₁ < x := lt_of_le_of_ne hx.1 h_eq
              obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope y (deriv y) hlt
                hy_cont.continuousOn (fun t _ => (hy_diff t).hasDerivAt)
              have hdc : deriv y c < 0 := hη (by
                rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hc.1.le)]
                linarith [hc.2, hx.2])
              have h_sub_pos : 0 < x - x₁ := sub_pos.mpr hlt
              have hy_lt : y x < y x₁ := by
                have := (div_lt_iff₀ h_sub_pos).mp (by rw [← hslope]; exact hdc)
                linarith
              linarith [hx₁_le.1]
          have h_lb : x₁ + η ≤ x₁ := by
            apply le_csInf hS_ne
            intro s hs
            by_contra h_lt
            push Not at h_lt
            by_cases hs1 : s < x₁
            · have := h_before s ⟨hs.1, hs1⟩
              rcases hs.2 with h1 | h2 <;> linarith
            · push Not at hs1
              have := h_in_int s ⟨hs1, h_lt⟩
              rcases hs.2 with h1 | h2 <;> linarith
          linarith
        let u : ℝ → ℝ := fun x => - y x
        let v : ℝ → ℝ := fun x => (Real.sqrt (u x))⁻¹
        have hu_ge : ∀ x ≥ x₀, ε / 2 ≤ u x := fun x hx => by
          dsimp [u]; linarith [(h_all x hx).1]
        have hu_deriv : ∀ x ≥ x₀, HasDerivAt u (-deriv y x) x := fun x _ =>
          (hy_diff x).hasDerivAt.neg
        have hv_deriv : ∀ x ≥ x₀, ∃ dv, HasDerivAt v dv x ∧ dv ≤ - (1 / (2 * Real.sqrt 2)) := by
          intro x hx
          have hux_pos : 0 < u x := lt_of_lt_of_le (half_pos hε) (hu_ge x hx)
          have hsqrt_pos : 0 < Real.sqrt (u x) := Real.sqrt_pos.mpr hux_pos
          have h_has := ((hu_deriv x hx).sqrt hux_pos.ne').inv hsqrt_pos.ne'
          refine ⟨_, h_has, ?_⟩
          have h_abs := (abs_lt.mp (hX0' x (le_trans hx₀ hx))).1
          have hdu_pos : 0 < -deriv y x := by linarith [(h_all x hx).2]
          have hdu_sq : (u x) ^ 3 / 2 < (-deriv y x) ^ 2 := by
            have h1 : (u x) ^ 3 - (ε / 2) ^ 3 / 2 < (-deriv y x) ^ 2 := by
              dsimp [u]; linarith
            have h2 : (ε / 2) ^ 3 ≤ (u x) ^ 3 := pow_le_pow_left₀ (half_pos hε).le (hu_ge x hx) 3
            linarith
          have h_rhs_nonneg : 0 ≤ u x * Real.sqrt (u x) / Real.sqrt 2 := by positivity
          have h_rhs_sq : (u x * Real.sqrt (u x) / Real.sqrt 2) ^ 2 = (u x) ^ 3 / 2 := by
            rw [div_pow, mul_pow, Real.sq_sqrt hux_pos.le, Real.sq_sqrt (by norm_num)]
            ring
          have hdu_ge : u x * Real.sqrt (u x) / Real.sqrt 2 < -deriv y x := by
            nlinarith [h_rhs_nonneg, hdu_pos.le, h_rhs_sq, hdu_sq]
          have h_eq : -(-deriv y x / (2 * Real.sqrt (u x))) / (Real.sqrt (u x)) ^ 2 =
              -(-deriv y x) / (2 * u x * Real.sqrt (u x)) := by
            rw [Real.sq_sqrt hux_pos.le]
            field_simp [hux_pos.ne', hsqrt_pos.ne']
          rw [h_eq]
          have h_denom_pos : 0 < 2 * u x * Real.sqrt (u x) := by positivity
          rw [div_le_iff₀ h_denom_pos]
          have h_s2 : 0 < Real.sqrt 2 := by positivity
          have h_eq2 : -(1 / (2 * Real.sqrt 2)) * (2 * u x * Real.sqrt (u x)) =
              -(u x * Real.sqrt (u x) / Real.sqrt 2) := by
            field_simp [h_s2.ne']
          linarith
        let x_end := x₀ + 2 * Real.sqrt 2 * v x₀ + 1
        have hx_lt : x₀ < x_end := by
          have hv0 : 0 < v x₀ := by
            dsimp [v]; exact inv_pos.mpr (Real.sqrt_pos.mpr (lt_of_lt_of_le (half_pos hε) (hu_ge x₀ le_rfl)))
          have hs2 : 0 < Real.sqrt 2 := by positivity
          nlinarith
        have hv_cont : ContinuousOn v (Icc x₀ x_end) := by
          intro x hx
          exact ((hy_cont.neg.continuousAt.sqrt).inv₀
            (Real.sqrt_pos.mpr (lt_of_lt_of_le (half_pos hε) (hu_ge x hx.1))).ne').continuousWithinAt
        have hv_diff : ∀ x ∈ Ioo x₀ x_end, HasDerivAt v (deriv v x) x := by
          intro x hx
          obtain ⟨dv, hdv, _⟩ := hv_deriv x hx.1.le
          rw [hdv.deriv]
          exact hdv
        obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope v (deriv v) hx_lt hv_cont hv_diff
        obtain ⟨dc, hdc, hdc_le⟩ := hv_deriv c hc.1.le
        have h_dv_eq : deriv v c = dc := hdc.deriv
        have h_sub_pos : 0 < x_end - x₀ := sub_pos.mpr hx_lt
        have hv_end : v x_end ≤ v x₀ - (1 / (2 * Real.sqrt 2)) * (x_end - x₀) := by
          have h1 : v x_end - v x₀ = dc * (x_end - x₀) := by
            rw [← h_dv_eq, hslope, div_mul_cancel₀ _ h_sub_pos.ne']
          have h2 : dc * (x_end - x₀) ≤ -(1 / (2 * Real.sqrt 2)) * (x_end - x₀) :=
            mul_le_mul_of_nonneg_right hdc_le h_sub_pos.le
          linarith
        have hv_end_pos : 0 < v x_end := by
          dsimp [v]; exact inv_pos.mpr (Real.sqrt_pos.mpr (lt_of_lt_of_le (half_pos hε) (hu_ge x_end hx_lt.le)))
        have hs2_pos : 0 < Real.sqrt 2 := by positivity
        have h_neg : v x₀ - (1 / (2 * Real.sqrt 2)) * (x_end - x₀) < 0 := by
          have : x_end - x₀ = 2 * Real.sqrt 2 * v x₀ + 1 := by ring
          rw [this]
          field_simp [hs2_pos.ne']
          linarith [hs2_pos]
        linarith
      by_cases h_all_lt : ∀ x ≥ X0, y x < -(ε / 2)
      · by_cases h_exists_neg : ∃ x₀ ≥ X0, deriv y x₀ < 0
        · obtain ⟨x₀, hx₀, hdy₀⟩ := h_exists_neg
          exact h_blowup x₀ hx₀ (h_all_lt x₀ hx₀).le hdy₀
        · push Not at h_exists_neg
          have h_pos_dy : ∀ x ≥ X0, Real.sqrt ((ε / 2) ^ 3 / 2) ≤ deriv y x := by
            intro x hx
            have h1 := (abs_lt.mp (hX0' x hx)).1
            have h2 : (y x) ^ 3 ≤ -(ε / 2) ^ 3 := by
              have := (h_all_lt x hx).le
              nlinarith [sq_nonneg (y x + ε / 2), sq_nonneg (y x), sq_nonneg (ε / 2)]
            have hsq : (ε / 2) ^ 3 / 2 ≤ (deriv y x) ^ 2 := by linarith
            have h0 : 0 ≤ Real.sqrt ((ε / 2) ^ 3 / 2) := Real.sqrt_nonneg _
            nlinarith [Real.sq_sqrt (by positivity : 0 ≤ (ε / 2) ^ 3 / 2), h_exists_neg x hx]
          have h_sqrt_pos : 0 < Real.sqrt ((ε / 2) ^ 3 / 2) := Real.sqrt_pos.mpr (by positivity)
          let x_end := X0 + (-(ε / 2) - y X0) / Real.sqrt ((ε / 2) ^ 3 / 2) + 1
          have hx_lt : X0 < x_end := by
            have h_pos_num : 0 < -(ε / 2) - y X0 := by linarith [h_all_lt X0 le_rfl]
            linarith [div_pos h_pos_num h_sqrt_pos]
          obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope y (deriv y) hx_lt
            hy_cont.continuousOn (fun t _ => (hy_diff t).hasDerivAt)
          have h_sub_pos : 0 < x_end - X0 := sub_pos.mpr hx_lt
          have hy_end : y X0 + Real.sqrt ((ε / 2) ^ 3 / 2) * (x_end - X0) ≤ y x_end := by
            have h1 : y x_end - y X0 = deriv y c * (x_end - X0) := by
              rw [hslope, div_mul_cancel₀ _ h_sub_pos.ne']
            have h2 : Real.sqrt ((ε / 2) ^ 3 / 2) * (x_end - X0) ≤ deriv y c * (x_end - X0) :=
              mul_le_mul_of_nonneg_right (h_pos_dy c hc.1.le) h_sub_pos.le
            linarith
          have h_ge_neg_eps : -(ε / 2) < y x_end := by
            have h1 : x_end - X0 = (-(ε / 2) - y X0) / Real.sqrt ((ε / 2) ^ 3 / 2) + 1 := by ring
            rw [h1, mul_add, mul_div_cancel₀ _ h_sqrt_pos.ne'] at hy_end
            linarith
          linarith [h_all_lt x_end hx_lt.le]
      · push Not at h_all_lt
        obtain ⟨x1, hx1, hy1⟩ := h_all_lt
        obtain ⟨x2, hx2, hy2⟩ := h_not x1
        have hx12 : x1 < x2 := by
          rcases eq_or_lt_of_le hx2 with rfl | hlt
          · linarith
          · exact hlt
        let T : Set ℝ := {t ∈ Icc x1 x2 | -(ε / 2) ≤ y t}
        have hT_ne : T.Nonempty := ⟨x1, ⟨le_rfl, hx12.le⟩, hy1⟩
        have hT_bdd : BddAbove T := ⟨x2, fun _ ht => ht.1.2⟩
        let t0 := sSup T
        have ht0_mem : t0 ∈ Icc x1 x2 :=
          ⟨le_csSup hT_bdd ⟨⟨le_rfl, hx12.le⟩, hy1⟩, csSup_le hT_ne (fun _ ht => ht.1.2)⟩
        have hy_t0 : -(ε / 2) ≤ y t0 := by
          have hT_closed : IsClosed T :=
            isClosed_Icc.inter (isClosed_Ici.preimage hy_cont)
          exact (hT_closed.csSup_mem hT_ne hT_bdd).2
        have ht0_lt : t0 < x2 := by
          by_cases h_eq : t0 = x2
          · rw [h_eq] at hy_t0; linarith
          · exact lt_of_le_of_ne ht0_mem.2 h_eq
        obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope y (deriv y) ht0_lt
          hy_cont.continuousOn (fun t _ => (hy_diff t).hasDerivAt)
        have hc_not : c ∉ T := fun hct => not_le_of_gt hc.1 (le_csSup hT_bdd hct)
        have hy_c : y c < -(ε / 2) := by
          simp only [T, mem_setOf_eq, mem_Icc, not_and, not_le] at hc_not
          exact hc_not ⟨le_trans ht0_mem.1 hc.1.le, hc.2.le⟩
        have hdy_c : deriv y c < 0 := by
          rw [hslope]
          exact div_neg_of_neg_of_pos (by linarith) (sub_pos.mpr ht0_lt)
        exact h_blowup c (le_trans hx1 (le_trans ht0_mem.1 hc.1.le)) hy_c.le hdy_c
    obtain ⟨X1, hX1⟩ := h_upper
    obtain ⟨X2, hX2⟩ := h_lower
    refine ⟨max X1 X2, fun x hx => ?_⟩
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [hX2 x (le_trans (le_max_right X1 X2) hx)],
      by linarith [hX1 x (le_trans (le_max_left X1 X2) hx)]⟩
  refine ⟨hy_lim, ?_⟩
  have hdy_sq_lim : Tendsto (fun x => (deriv y x) ^ 2) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x => ((deriv y x) ^ 2 + (y x) ^ 3) - (y x) ^ 3) atTop (𝓝 (0 - 0 ^ 3)) :=
      limy.sub (hy_lim.pow 3)
    simpa using h1
  rw [Metric.tendsto_atTop] at hdy_sq_lim ⊢
  intro ε hε
  obtain ⟨X, hX⟩ := hdy_sq_lim (ε ^ 2) (pow_pos hε 2)
  refine ⟨X, fun x hx => ?_⟩
  have h1 := hX x hx
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at h1
  rw [Real.dist_eq, sub_zero, abs_lt]
  constructor <;> nlinarith [sq_nonneg (deriv y x), sq_nonneg ε]

end Thsis.Unit101

