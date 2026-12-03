import Statements.PutnamBench.Putnam1982B5

open Set Function Filter Topology Polynomial Real
open PutnamBench

namespace Thsis.Unit135

private lemma exp_mul_log_lt {u : ℝ} (hu : Real.exp 1 < u) : Real.exp 1 * Real.log u < u := by
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have ht_pos : 0 < u / Real.exp 1 := div_pos (lt_trans he_pos hu) he_pos
  have ht_ne : u / Real.exp 1 ≠ 1 := by
    intro h
    rw [div_eq_one_iff_eq he_pos.ne'] at h
    linarith
  have h_lt : Real.log (u / Real.exp 1) < u / Real.exp 1 - 1 :=
    Real.log_lt_sub_one_of_pos ht_pos ht_ne
  rw [Real.log_div (lt_trans he_pos hu).ne' he_pos.ne', Real.log_exp] at h_lt
  have h_log : Real.log u < u / Real.exp 1 := by linarith
  calc Real.exp 1 * Real.log u < Real.exp 1 * (u / Real.exp 1) := by gcongr
    _ = u := mul_div_cancel₀ u he_pos.ne'

private lemma log_div_id_strictAntiOn :
    StrictAntiOn (fun y : ℝ => Real.log y / y) (Set.Ici (Real.exp 1)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici (Real.exp 1))
  · refine ContinuousOn.div (Real.continuousOn_log.mono ?_) continuousOn_id ?_
    · intro y hy
      exact (lt_of_lt_of_le (Real.exp_pos 1) hy).ne'
    · intro y hy
      exact (lt_of_lt_of_le (Real.exp_pos 1) hy).ne'
  · intro y hy
    rw [interior_Ici] at hy
    have he : 0 < Real.exp 1 := Real.exp_pos 1
    have hy_pos : 0 < y := lt_trans he hy
    have h_deriv : HasDerivAt (fun t : ℝ => Real.log t / t) ((1 - Real.log y) / y ^ 2) y := by
      have h1 : HasDerivAt Real.log y⁻¹ y := Real.hasDerivAt_log hy_pos.ne'
      have h2 : HasDerivAt (fun t : ℝ => t) 1 y := hasDerivAt_id y
      refine (h1.div h2 hy_pos.ne').congr_deriv ?_
      field_simp
    rw [h_deriv.deriv]
    have h_log_gt : 1 < Real.log y := by
      rw [← Real.log_exp 1]
      exact Real.log_lt_log he hy
    exact div_neg_of_neg_of_pos (by linarith) (sq_pos_of_pos hy_pos)

/-- Unit 135: PutnamBench.putnam_1982_b5 (Putnam 1982 B5). Prove exactly this statement; do not change it. -/
theorem proof (T : Set ℝ)
(hT : T = Ioi (Real.exp (Real.exp 1)))
(S : ℝ → ℕ → ℝ)
(hS : ∀ x ∈ T, S x 0 = (Real.exp 1) ∧ ∀ n : ℕ, S x (n + 1) = Real.logb (S x n) x)
(g : ℝ → ℝ)
: ∀ x ∈ T, (∃ L : ℝ, Tendsto (S x) atTop (𝓝 L)) ∧
(∀ x ∈ T, Tendsto (S x) atTop (𝓝 (g x))) → ContinuousOn g T := by
  have h_conv : ∀ x ∈ T, ∃ L : ℝ, Real.exp 1 < L ∧
      L * Real.log L = Real.log x ∧ Tendsto (S x) atTop (𝓝 L) := by
    intro x hx
    rw [hT, Set.mem_Ioi] at hx
    have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
    have he_gt1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
    have hx_pos : 0 < x := lt_trans (Real.exp_pos _) hx
    have hlogx_gt : Real.exp 1 < Real.log x := by
      rw [← Real.log_exp (Real.exp 1)]
      exact Real.log_lt_log (Real.exp_pos _) hx
    have h_fx_anti : ∀ {a b : ℝ}, 1 < a → a < b → Real.log x / Real.log b < Real.log x / Real.log a := by
      intro a b ha hab
      have ha_pos : 0 < Real.log a := Real.log_pos ha
      have hlog_lt : Real.log a < Real.log b := Real.log_lt_log (lt_trans zero_lt_one ha) hab
      have hlogx_pos : 0 < Real.log x := lt_trans he_pos hlogx_gt
      exact div_lt_div_of_pos_left hlogx_pos ha_pos hlog_lt
    have hS0 : S x 0 = Real.exp 1 := (hS x (by rw [hT]; exact hx)).1
    have hS_step : ∀ n : ℕ, S x (n + 1) = Real.log x / Real.log (S x n) := by
      intro n
      rw [(hS x (by rw [hT]; exact hx)).2 n, Real.logb]
    have hS1 : S x 1 = Real.log x := by
      rw [hS_step 0, hS0, Real.log_exp, div_one]
    have hS2_gt : Real.exp 1 < S x 2 := by
      rw [hS_step 1, hS1]
      have h_mul := exp_mul_log_lt hlogx_gt
      have h_llx_pos : 0 < Real.log (Real.log x) := Real.log_pos (lt_trans he_gt1 hlogx_gt)
      exact (lt_div_iff₀ h_llx_pos).mpr h_mul
    have hS2_lt : S x 2 < S x 1 := by
      rw [hS_step 1, hS1]
      have h_llx_gt1 : 1 < Real.log (Real.log x) := by
        rw [← Real.log_exp 1]
        exact Real.log_lt_log he_pos hlogx_gt
      exact div_lt_self (lt_trans he_pos hlogx_gt) h_llx_gt1
    have h_even_odd : ∀ k : ℕ,
        Real.exp 1 ≤ S x (2 * k) ∧ S x (2 * k) < S x (2 * k + 2) ∧ S x (2 * k + 2) < S x (2 * k + 1) := by
      intro k
      induction k with
      | zero =>
        rw [mul_zero, zero_add, zero_add]
        exact ⟨hS0.ge, by rw [hS0]; exact hS2_gt, hS2_lt⟩
      | succ k ih =>
        rcases ih with ⟨he_le, h_lt1, h_lt2⟩
        have h1_lt_2k : 1 < S x (2 * k) := lt_of_lt_of_le he_gt1 he_le
        have h1_lt_2k2 : 1 < S x (2 * k + 2) := lt_trans h1_lt_2k h_lt1
        have h_odd_step1 : S x (2 * k + 2) < S x (2 * k + 3) := by
          rw [show 2 * k + 2 = (2 * k + 1) + 1 by ring, hS_step (2 * k + 1),
              show 2 * k + 3 = (2 * k + 2) + 1 by ring, hS_step (2 * k + 2)]
          exact h_fx_anti h1_lt_2k2 h_lt2
        have h_odd_step2 : S x (2 * k + 3) < S x (2 * k + 1) := by
          rw [show 2 * k + 3 = (2 * k + 2) + 1 by ring, hS_step (2 * k + 2),
              show 2 * k + 1 = (2 * k) + 1 by ring, hS_step (2 * k)]
          exact h_fx_anti h1_lt_2k h_lt1
        have h_even_step1 : S x (2 * k + 2) < S x (2 * (k + 1) + 2) := by
          rw [show 2 * k + 2 = (2 * k + 1) + 1 by ring, hS_step (2 * k + 1),
              show 2 * (k + 1) + 2 = (2 * k + 3) + 1 by ring, hS_step (2 * k + 3)]
          exact h_fx_anti (lt_trans h1_lt_2k2 h_odd_step1) h_odd_step2
        have h_even_step2 : S x (2 * (k + 1) + 2) < S x (2 * (k + 1) + 1) := by
          rw [show 2 * (k + 1) + 1 = (2 * k + 2) + 1 by ring, hS_step (2 * k + 2),
              show 2 * (k + 1) + 2 = (2 * k + 3) + 1 by ring, hS_step (2 * k + 3)]
          exact h_fx_anti h1_lt_2k2 h_odd_step1
        refine ⟨?_, h_even_step1, h_even_step2⟩
        have : 2 * (k + 1) = 2 * k + 2 := by ring
        rw [this]
        exact (lt_of_le_of_lt he_le h_lt1).le
    have h_even_mono : Monotone (fun k => S x (2 * k)) := by
      apply monotone_nat_of_le_succ
      intro k
      have := (h_even_odd k).2.1
      rw [show 2 * (k + 1) = 2 * k + 2 by ring]
      exact this.le
    have h_odd_anti : Antitone (fun k => S x (2 * k + 1)) := by
      apply antitone_nat_of_succ_le
      intro k
      have h1 := (h_even_odd k).2.1
      have h2 := (h_even_odd k).1
      have h_lt : S x (2 * k + 3) < S x (2 * k + 1) := by
        rw [show 2 * k + 3 = (2 * k + 2) + 1 by ring, hS_step (2 * k + 2), hS_step (2 * k)]
        exact h_fx_anti (lt_of_lt_of_le he_gt1 h2) h1
      rw [show 2 * (k + 1) + 1 = 2 * k + 3 by ring]
      exact h_lt.le
    have h_even_bdd : BddAbove (Set.range (fun k => S x (2 * k))) := by
      refine ⟨S x 1, ?_⟩
      rintro _ ⟨k, rfl⟩
      have h1 := (h_even_odd k).2.1
      have h2 := (h_even_odd k).2.2
      have h3 : S x (2 * k + 1) ≤ S x 1 := h_odd_anti (Nat.zero_le k)
      linarith
    have h_odd_bdd : BddBelow (Set.range (fun k => S x (2 * k + 1))) := by
      refine ⟨Real.exp 1, ?_⟩
      rintro _ ⟨k, rfl⟩
      have h1 := (h_even_odd k).1
      have h2 := (h_even_odd k).2.1
      have h3 : S x (2 * k + 2) < S x (2 * k + 1) := (h_even_odd k).2.2
      linarith
    let A : ℝ := ⨆ k, S x (2 * k)
    let B : ℝ := ⨅ k, S x (2 * k + 1)
    have hA_tend : Tendsto (fun k => S x (2 * k)) atTop (𝓝 A) :=
      tendsto_atTop_ciSup h_even_mono h_even_bdd
    have hB_tend : Tendsto (fun k => S x (2 * k + 1)) atTop (𝓝 B) :=
      tendsto_atTop_ciInf h_odd_anti h_odd_bdd
    have hA_gt : Real.exp 1 < A := by
      have h1 : S x (2 * 1) ≤ A := le_ciSup h_even_bdd 1
      have h2 : S x (2 * 1) = S x 2 := rfl
      linarith
    have hB_ge_A : A ≤ B := by
      apply le_of_tendsto_of_tendsto hA_tend hB_tend
      filter_upwards with k
      have h1 := (h_even_odd k).2.1
      have h2 := (h_even_odd k).2.2
      linarith
    have hB_gt : Real.exp 1 < B := lt_of_lt_of_le hA_gt hB_ge_A
    have h_f_cont : ∀ {y : ℝ}, Real.exp 1 < y →
        ContinuousAt (fun t : ℝ => Real.log x / Real.log t) y := by
      intro y hy
      have hy1 : 1 < y := lt_trans he_gt1 hy
      have hlogy_ne : Real.log y ≠ 0 := (Real.log_pos hy1).ne'
      exact continuousAt_const.div (Real.continuousAt_log (lt_trans zero_lt_one hy1).ne') hlogy_ne
    have hB_eq : B = Real.log x / Real.log A := by
      have h1 : Tendsto (fun k => Real.log x / Real.log (S x (2 * k))) atTop (𝓝 (Real.log x / Real.log A)) :=
        (h_f_cont hA_gt).tendsto.comp hA_tend
      have h2 : (fun k => Real.log x / Real.log (S x (2 * k))) = (fun k => S x (2 * k + 1)) := by
        ext k; exact (hS_step (2 * k)).symm
      rw [h2] at h1
      exact tendsto_nhds_unique hB_tend h1
    have hA_eq : A = Real.log x / Real.log B := by
      have h1 : Tendsto (fun k => Real.log x / Real.log (S x (2 * k + 1))) atTop (𝓝 (Real.log x / Real.log B)) :=
        (h_f_cont hB_gt).tendsto.comp hB_tend
      have h2 : (fun k => Real.log x / Real.log (S x (2 * k + 1))) = (fun k => S x (2 * (k + 1))) := by
        ext k
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring, hS_step (2 * k + 1)]
      rw [h2] at h1
      have hA_shift : Tendsto (fun k => S x (2 * (k + 1))) atTop (𝓝 A) :=
        hA_tend.comp (tendsto_add_atTop_nat 1)
      exact tendsto_nhds_unique hA_shift h1
    have hAB_eq : A = B := by
      have hA_ne : A ≠ 0 := (lt_trans he_pos hA_gt).ne'
      have hB_ne : B ≠ 0 := (lt_trans he_pos hB_gt).ne'
      have h_logA_ne : Real.log A ≠ 0 := (Real.log_pos (lt_trans he_gt1 hA_gt)).ne'
      have h_logB_ne : Real.log B ≠ 0 := (Real.log_pos (lt_trans he_gt1 hB_gt)).ne'
      have h_mulA : B * Real.log A = Real.log x := (eq_div_iff h_logA_ne).mp hB_eq
      have h_mulB : A * Real.log B = Real.log x := (eq_div_iff h_logB_ne).mp hA_eq
      have h_div : Real.log A / A = Real.log B / B := by
        rw [div_eq_div_iff hA_ne hB_ne]
        linarith
      exact log_div_id_strictAntiOn.injOn hA_gt.le hB_gt.le h_div
    have hS_tend : Tendsto (S x) atTop (𝓝 A) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      rcases Metric.tendsto_atTop.mp hA_tend ε hε with ⟨K₁, hK₁⟩
      rcases Metric.tendsto_atTop.mp hB_tend ε hε with ⟨K₂, hK₂⟩
      refine ⟨max (2 * K₁) (2 * K₂ + 1), fun n hn => ?_⟩
      rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · rw [← two_mul]
        exact hK₁ k (by omega)
      · rw [hAB_eq]
        exact hK₂ k (by omega)
    have h_eq_log : A * Real.log A = Real.log x := by
      rw [← hAB_eq] at hB_eq
      have h_logA_ne : Real.log A ≠ 0 := (Real.log_pos (lt_trans he_gt1 hA_gt)).ne'
      exact (eq_div_iff h_logA_ne).mp hB_eq
    exact ⟨A, hA_gt, h_eq_log, hS_tend⟩
  intro _ _ ⟨_, hg⟩
  · have hg_prop : ∀ y ∈ T, Real.exp 1 < g y ∧ g y * Real.log (g y) = Real.log y := by
      intro y hy
      rcases h_conv y hy with ⟨L, hL_gt, hL_eq, hL_tend⟩
      have hLg : L = g y := tendsto_nhds_unique hL_tend (hg y hy)
      rw [← hLg]
      exact ⟨hL_gt, hL_eq⟩
    have h_psi_mono : StrictMonoOn (fun y : ℝ => y * Real.log y) (Set.Ici (Real.exp 1)) := by
      apply strictMonoOn_of_deriv_pos (convex_Ici (Real.exp 1))
      · refine ContinuousOn.mul continuousOn_id (ContinuousOn.mono Real.continuousOn_log ?_)
        intro y hy
        exact (lt_of_lt_of_le (Real.exp_pos 1) hy).ne'
      · intro y hy
        rw [interior_Ici] at hy
        have hy_pos : 0 < y := lt_trans (Real.exp_pos 1) hy
        have h_d : HasDerivAt (fun t : ℝ => t * Real.log t) (1 * Real.log y + y * y⁻¹) y :=
          (hasDerivAt_id y).mul (Real.hasDerivAt_log hy_pos.ne')
        rw [h_d.deriv, one_mul, mul_inv_cancel₀ hy_pos.ne']
        have h_log_pos : 0 < Real.log y := Real.log_pos (lt_trans (Real.one_lt_exp_iff.mpr zero_lt_one) hy)
        linarith
    rw [continuousOn_iff_continuous_domRestrict]
    rw [Metric.continuous_iff]
    rintro ⟨x₀, hx₀⟩ ε hε
    rcases hg_prop x₀ hx₀ with ⟨hgx₀_gt, hgx₀_eq⟩
    let ε' := min (ε / 2) ((g x₀ - Real.exp 1) / 2)
    have hε'_pos : 0 < ε' := lt_min (half_pos hε) (half_pos (sub_pos.mpr hgx₀_gt))
    let y₁ := g x₀ - ε'
    let y₂ := g x₀ + ε'
    have hy₁_ge : Real.exp 1 < y₁ := by
      dsimp [y₁, ε']
      linarith [min_le_right (ε / 2) ((g x₀ - Real.exp 1) / 2)]
    have hy₁_lt : y₁ < g x₀ := by dsimp [y₁]; linarith
    have hy₂_gt : g x₀ < y₂ := by dsimp [y₂]; linarith
    have h_psi_lt1 : y₁ * Real.log y₁ < Real.log x₀ := by
      rw [← hgx₀_eq]
      exact h_psi_mono hy₁_ge.le hgx₀_gt.le hy₁_lt
    have h_psi_lt2 : Real.log x₀ < y₂ * Real.log y₂ := by
      rw [← hgx₀_eq]
      exact h_psi_mono hgx₀_gt.le (lt_trans hgx₀_gt hy₂_gt).le hy₂_gt
    have hx₀_pos : 0 < x₀ := by
      rw [hT, Set.mem_Ioi] at hx₀
      exact lt_trans (Real.exp_pos _) hx₀
    have h_log_cont : ContinuousAt Real.log x₀ := Real.continuousAt_log hx₀_pos.ne'
    have h_nhds : {y : ℝ | y₁ * Real.log y₁ < Real.log y ∧ Real.log y < y₂ * Real.log y₂} ∈ 𝓝 x₀ :=
      (h_log_cont.preimage_mem_nhds (Ioo_mem_nhds h_psi_lt1 h_psi_lt2))
    rcases Metric.mem_nhds_iff.mp h_nhds with ⟨δ, hδ_pos, hδ_sub⟩
    refine ⟨δ, hδ_pos, fun ⟨y, hy⟩ hy_dist => ?_⟩
    have hy_ball : y ∈ Metric.ball x₀ δ := hy_dist
    have hy_log : y₁ * Real.log y₁ < Real.log y ∧ Real.log y < y₂ * Real.log y₂ := hδ_sub hy_ball
    rcases hg_prop y hy with ⟨hgy_gt, hgy_eq⟩
    rw [← hgy_eq] at hy_log
    have h_gy_gt : y₁ < g y := by
      by_contra h_le
      push Not at h_le
      have := h_psi_mono.monotoneOn hgy_gt.le hy₁_ge.le h_le
      linarith [hy_log.1]
    have h_gy_lt : g y < y₂ := by
      by_contra h_le
      push Not at h_le
      have := h_psi_mono.monotoneOn (lt_trans hgx₀_gt hy₂_gt).le hgy_gt.le h_le
      linarith [hy_log.2]
    simp only [Set.domRestrict_apply, Real.dist_eq, abs_lt]
    have hε'_le : ε' ≤ ε / 2 := min_le_left _ _
    constructor <;> dsimp [y₁, y₂] at h_gy_gt h_gy_lt <;> linarith

end Thsis.Unit135
