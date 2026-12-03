import Statements.PutnamBench.Putnam1982A4

open Function Filter Topology
open PutnamBench

namespace Thsis.Unit133

/-- Unit 133: PutnamBench.putnam_1982_a4 (Putnam 1982 A4). Prove exactly this statement; do not change it. -/
theorem proof (hdiffeq : (ℝ → ℝ) → (ℝ → ℝ) → Prop)
    (hdiffeq_def : ∀ y z,
      hdiffeq y z ↔
        y 0 = 1 ∧ z 0 = 0 ∧
        ContDiff ℝ 1 y ∧ ContDiff ℝ 1 z ∧
        (∀ x : ℝ, deriv y x = -1 * (z x)^3 ∧ deriv z x = (y x)^3))
    (f g : ℝ → ℝ)
    (hfgsat : hdiffeq f g)
    (hfgonly : ¬(∃ f' g' : ℝ → ℝ, (f ≠ f' ∨ g ≠ g') ∧ hdiffeq f' g')) :
    ∃ L : ℝ, L > 0 ∧ Function.Periodic f L ∧ Function.Periodic g L := by
  rw [hdiffeq_def] at hfgsat
  rcases hfgsat with ⟨hf0, hg0, hfC1, hgC1, hderiv⟩
  have hf_diff : Differentiable ℝ f := hfC1.differentiable (by norm_num)
  have hg_diff : Differentiable ℝ g := hgC1.differentiable (by norm_num)
  have hf_cont : Continuous f := hf_diff.continuous
  have hg_cont : Continuous g := hg_diff.continuous
  have h_const_sum : ∀ x : ℝ, f x ^ 4 + g x ^ 4 = 1 := by
    let H : ℝ → ℝ := fun x => f x ^ 4 + g x ^ 4
    have hH_deriv : ∀ x : ℝ, HasDerivAt H 0 x := by
      intro x
      have hf' := (hf_diff x).hasDerivAt
      have hg' := (hg_diff x).hasDerivAt
      have h1 : HasDerivAt (fun t => f t ^ 4) (4 * f x ^ 3 * deriv f x) x :=
        (hf'.pow 4).congr_deriv (by norm_num)
      have h2 : HasDerivAt (fun t => g t ^ 4) (4 * g x ^ 3 * deriv g x) x :=
        (hg'.pow 4).congr_deriv (by norm_num)
      refine (h1.add h2).congr_deriv ?_
      rcases hderiv x with ⟨hdf, hdg⟩
      rw [hdf, hdg]
      ring
    have hH_eq : ∀ x : ℝ, H x = H 0 :=
      fun x => is_const_of_deriv_eq_zero (fun t => (hH_deriv t).differentiableAt)
        (fun t => (hH_deriv t).deriv) x 0
    intro x
    have h0 : H 0 = 1 := by
      dsimp [H]
      rw [hf0, hg0]
      norm_num
    rw [← h0]
    exact hH_eq x
  have h_exists_nonpos : ∃ x₁ : ℝ, 0 < x₁ ∧ f x₁ ≤ 0 := by
    by_contra h_all_pos
    push Not at h_all_pos
    have hf_pos : ∀ x : ℝ, 0 ≤ x → 0 < f x := by
      intro x hx
      rcases eq_or_lt_of_le hx with rfl | hlt
      · rw [hf0]; norm_num
      · exact h_all_pos x hlt
    have hg_mono : StrictMonoOn g (Set.Ici 0) := by
      apply strictMonoOn_of_deriv_pos (convex_Ici 0) hg_cont.continuousOn
      intro x hx
      rw [interior_Ici] at hx
      rw [(hderiv x).2]
      exact pow_pos (hf_pos x hx.le) 3
    have hg1_pos : 0 < g 1 := by
      rw [← hg0]
      exact hg_mono (by norm_num : (0 : ℝ) ∈ Set.Ici 0) (by norm_num : (1 : ℝ) ∈ Set.Ici 0) zero_lt_one
    let c : ℝ := g 1 ^ 3
    have hc_pos : 0 < c := pow_pos hg1_pos 3
    let x₁ : ℝ := 1 + (f 1 + 1) / c
    have hx₁_gt : 1 < x₁ := by
      have hf1_pos : 0 < f 1 := hf_pos 1 (by norm_num)
      dsimp [x₁]
      linarith [div_pos (by linarith : 0 < f 1 + 1) hc_pos]
    have h_mvt : ∃ ξ ∈ Set.Ioo 1 x₁, deriv f ξ = (f x₁ - f 1) / (x₁ - 1) := by
      apply exists_deriv_eq_slope f hx₁_gt hf_cont.continuousOn
      exact fun x _ => hf_diff.differentiableAt.differentiableWithinAt
    rcases h_mvt with ⟨ξ, hξ, hξ_eq⟩
    have hξ_ge1 : 1 ≤ ξ := hξ.1.le
    have hgξ_ge : g 1 ≤ g ξ := by
      rcases eq_or_lt_of_le hξ_ge1 with rfl | hlt
      · exact le_rfl
      · exact (hg_mono (by norm_num : (1 : ℝ) ∈ Set.Ici 0) (by linarith : (0 : ℝ) ≤ ξ) hlt).le
    have h_deriv_le : deriv f ξ ≤ -c := by
      rw [(hderiv ξ).1]
      have h_pow : g 1 ^ 3 ≤ g ξ ^ 3 := pow_le_pow_left₀ hg1_pos.le hgξ_ge 3
      dsimp [c]
      linarith
    have h_fx₁ : f x₁ ≤ f 1 - c * (x₁ - 1) := by
      rw [hξ_eq, div_le_iff₀ (sub_pos.mpr hx₁_gt)] at h_deriv_le
      linarith
    have h_calc : f 1 - c * (x₁ - 1) = -1 := by
      dsimp [x₁]
      have hc_ne : c ≠ 0 := hc_pos.ne'
      field_simp
      ring
    have h_lt0 : f x₁ < 0 := by linarith
    have h_gt0 : 0 < f x₁ := hf_pos x₁ (by linarith)
    linarith
  rcases h_exists_nonpos with ⟨x₁, hx₁_pos, hx₁_nonpos⟩
  have h_ivt : ∃ x ∈ Set.Icc 0 x₁, f x = 0 := by
    apply intermediate_value_Icc' hx₁_pos.le hf_cont.continuousOn
    exact ⟨hx₁_nonpos, by rw [hf0]; norm_num⟩
  have h_near0 : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Set.Ioo (-δ) δ, 0 < f x := by
    have h_nhds : {x : ℝ | 0 < f x} ∈ 𝓝 (0 : ℝ) :=
      hf_cont.continuousAt.preimage_mem_nhds (by rw [hf0]; exact Ioi_mem_nhds zero_lt_one)
    rcases Metric.mem_nhds_iff.mp h_nhds with ⟨δ, hδ_pos, hδ_sub⟩
    refine ⟨δ, hδ_pos, fun x hx => hδ_sub ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact hx
  rcases h_near0 with ⟨δ, hδ_pos, hδ_pos_f⟩
  let S : Set ℝ := {x : ℝ | δ ≤ x ∧ f x = 0}
  have hS_closed : IsClosed S :=
    isClosed_Ici.inter (isClosed_eq hf_cont continuous_const)
  have hS_bdd : BddBelow S := ⟨δ, fun _ hx => hx.1⟩
  have hS_ne : S.Nonempty := by
    rcases h_ivt with ⟨x, hx_icc, hx_zero⟩
    refine ⟨x, ?_, hx_zero⟩
    by_contra h_lt
    push Not at h_lt
    have hx_mem : x ∈ Set.Ioo (-δ) δ := ⟨by linarith [hx_icc.1], h_lt⟩
    have := hδ_pos_f x hx_mem
    linarith
  let a : ℝ := sInf S
  have ha_mem : a ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have ha_pos : 0 < a := lt_of_lt_of_le hδ_pos ha_mem.1
  have hfa : f a = 0 := ha_mem.2
  have hf_pos_on : ∀ x ∈ Set.Ico 0 a, 0 < f x := by
    intro x ⟨hx0, hxa⟩
    by_contra hx_nonpos
    push Not at hx_nonpos
    have h_ivt' : ∃ y ∈ Set.Icc 0 x, f y = 0 := by
      apply intermediate_value_Icc' hx0 hf_cont.continuousOn
      exact ⟨hx_nonpos, by rw [hf0]; norm_num⟩
    rcases h_ivt' with ⟨y, hy_icc, hy_zero⟩
    have hy_ge_δ : δ ≤ y := by
      by_contra h_lt
      push Not at h_lt
      have hy_mem : y ∈ Set.Ioo (-δ) δ := ⟨by linarith [hy_icc.1], h_lt⟩
      have := hδ_pos_f y hy_mem
      linarith
    have hy_in_S : y ∈ S := ⟨hy_ge_δ, hy_zero⟩
    have ha_le_y : a ≤ y := csInf_le hS_bdd hy_in_S
    linarith [hy_icc.2]
  have hg_mono_a : StrictMonoOn g (Set.Icc 0 a) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 a) hg_cont.continuousOn
    intro x hx
    rw [interior_Icc] at hx
    rw [(hderiv x).2]
    exact pow_pos (hf_pos_on x ⟨hx.1.le, hx.2⟩) 3
  have hga_pos : 0 < g a := by
    rw [← hg0]
    exact hg_mono_a (Set.left_mem_Icc.mpr ha_pos.le) (Set.right_mem_Icc.mpr ha_pos.le) ha_pos
  have hga : g a = 1 := by
    have h_sum := h_const_sum a
    rw [hfa, zero_pow (by norm_num), zero_add] at h_sum
    have h_sq : g a ^ 2 = 1 := by nlinarith [sq_nonneg (g a)]
    nlinarith
  let f₁ : ℝ → ℝ := fun x => g (x + a)
  let g₁ : ℝ → ℝ := fun x => -f (x + a)
  have hf₁_sat : hdiffeq f₁ g₁ := by
    rw [hdiffeq_def]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · dsimp [f₁]; simp [hga]
    · dsimp [g₁]; simp [hfa]
    · exact hgC1.comp (contDiff_id.add contDiff_const)
    · exact (hfC1.comp (contDiff_id.add contDiff_const)).neg
    · intro x
      have h_shift : HasDerivAt (fun t => t + a) 1 x := by
        simpa using (hasDerivAt_id x).add_const a
      have hf₁_d : HasDerivAt f₁ (deriv g (x + a)) x :=
        ((hg_diff (x + a)).hasDerivAt.comp x h_shift).congr_deriv (by ring)
      have hg₁_d : HasDerivAt g₁ (-deriv f (x + a)) x :=
        (((hf_diff (x + a)).hasDerivAt.comp x h_shift).neg).congr_deriv (by ring)
      rw [hf₁_d.deriv, hg₁_d.deriv]
      rcases hderiv (x + a) with ⟨hdf, hdg⟩
      rw [hdf, hdg]
      dsimp [f₁, g₁]
      constructor <;> ring
  have h_eq_fg : f = f₁ ∧ g = g₁ := by
    by_contra h_ne
    apply hfgonly
    refine ⟨f₁, g₁, ?_, hf₁_sat⟩
    tauto
  have hf_shift : ∀ x : ℝ, f (x + a) = -g x := by
    intro x
    have h := congr_fun h_eq_fg.2 x
    dsimp [g₁] at h
    linarith
  have hg_shift : ∀ x : ℝ, g (x + a) = f x := by
    intro x
    have h := congr_fun h_eq_fg.1 x
    dsimp [f₁] at h
    exact h.symm
  refine ⟨4 * a, by linarith, ?_, ?_⟩
  · intro x
    calc f (x + 4 * a) = f ((x + 3 * a) + a) := by ring_nf
      _ = -g (x + 3 * a) := hf_shift _
      _ = -g ((x + 2 * a) + a) := by ring_nf
      _ = -f (x + 2 * a) := by rw [hg_shift]
      _ = -f ((x + a) + a) := by ring_nf
      _ = -(-g (x + a)) := by rw [hf_shift]
      _ = g (x + a) := by ring
      _ = f x := hg_shift x
  · intro x
    calc g (x + 4 * a) = g ((x + 3 * a) + a) := by ring_nf
      _ = f (x + 3 * a) := hg_shift _
      _ = f ((x + 2 * a) + a) := by ring_nf
      _ = -g (x + 2 * a) := hf_shift _
      _ = -g ((x + a) + a) := by ring_nf
      _ = -f (x + a) := by rw [hg_shift]
      _ = -(-g x) := by rw [hf_shift]
      _ = g x := by ring

end Thsis.Unit133
