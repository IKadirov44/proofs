import Statements.PutnamBench.Putnam1969B4

open scoped Real EuclideanGeometry
open PutnamBench

namespace Thsis.Unit68

private lemma sum_Ico_sub (g : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ k ∈ Finset.Ico a b, (g (k + 1) - g k) = g b - g a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih => rw [Finset.sum_Ico_succ_top hab, ih]; ring

private lemma abs_sub_le_sum_range (g : ℕ → ℝ) :
    ∀ {i j n : ℕ}, i ≤ j → j ≤ n →
      |g j - g i| ≤ ∑ k ∈ Finset.range n, |g (k + 1) - g k| := by
  intro i j n hij hjn
  have h1 : |g j - g i| ≤ ∑ k ∈ Finset.Ico i j, |g (k + 1) - g k| := by
    rw [← sum_Ico_sub g hij]
    exact Finset.abs_sum_le_sum_abs _ _
  have h2 : ∑ k ∈ Finset.Ico i j, |g (k + 1) - g k| ≤ ∑ k ∈ Finset.range n, |g (k + 1) - g k| := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => abs_nonneg _)
    intro k hk
    rw [Finset.mem_Ico] at hk
    rw [Finset.mem_range]
    omega
  exact h1.trans h2

private lemma oangle_rightAngleRotation_self {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [Fact (Module.finrank ℝ V = 2)]
    (o : Orientation ℝ V (Fin 2)) {x : V} (hx : x ≠ 0) :
    o.oangle x (o.rightAngleRotation x) = ↑(π / 2) := by
  have hrot_ne : o.rightAngleRotation x ≠ 0 := by
    intro h
    apply hx
    have hnorm := LinearIsometryEquiv.norm_map o.rightAngleRotation x
    rw [h, norm_zero, eq_comm, norm_eq_zero] at hnorm
    exact hnorm
  rw [o.oangle_eq_iff_eq_pos_smul_rotation_of_ne_zero hx hrot_ne]
  refine ⟨1, one_pos, ?_⟩
  rw [one_smul, o.rotation_pi_div_two]

/-- Unit 68: PutnamBench.putnam_1969_b4 (Putnam 1969 B4). Prove exactly this statement; do not change it. -/
theorem proof (Γ : ℝ → EuclideanSpace ℝ (Fin 2))
    (Γ_cts : ContinuousOn Γ (Set.Icc 0 1))
    (hΓ : eVariationOn Γ (Set.Icc 0 1) = 1) :
    letI : Module.Oriented ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2) := ⟨Module.Basis.orientation <| PiLp.basisFun 2 ℝ (Fin 2)⟩
    letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) := ⟨finrank_euclideanSpace_fin⟩
    ∃ (a b c d : EuclideanSpace ℝ (Fin 2)), Γ '' (Set.Icc 0 1) ⊆
      convexHull ℝ {a, b, c, d} ∧ dist a b * dist b c = 1/4 ∧
      letI π_div_2 := Real.Angle.coe <| π / 2
      (∡ a b c = π_div_2 ∧ ∡ b c d = π_div_2 ∧ ∡ c d a = π_div_2 ∧ ∡ d a b = π_div_2) := by
  let o : Orientation ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2) :=
    Module.Basis.orientation (PiLp.basisFun 2 ℝ (Fin 2))
  letI : Module.Oriented ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2) := ⟨o⟩
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) := ⟨finrank_euclideanSpace_fin⟩
  let v₀ := Γ 1 - Γ 0
  let e₁ : EuclideanSpace ℝ (Fin 2) :=
    if hv : v₀ = 0 then EuclideanSpace.single 0 1 else (‖v₀‖⁻¹) • v₀
  have he₁_norm : ‖e₁‖ = 1 := by
    by_cases hv : v₀ = 0
    · simp [e₁, hv]
    · simp only [e₁, dif_neg hv, norm_smul, norm_inv, norm_norm]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)
  have he₁_ne : e₁ ≠ 0 := by
    intro h
    rw [h, norm_zero] at he₁_norm
    norm_num at he₁_norm
  let e₂ : EuclideanSpace ℝ (Fin 2) := o.rightAngleRotation e₁
  have he₂_norm : ‖e₂‖ = 1 := by
    dsimp [e₂]
    rw [LinearIsometryEquiv.norm_map, he₁_norm]
  have he₂_ne : e₂ ≠ 0 := by
    intro h
    rw [h, norm_zero] at he₂_norm
    norm_num at he₂_norm
  have he_ortho_inner : inner ℝ e₁ e₂ = 0 := by
    rw [real_inner_comm]
    exact o.inner_rightAngleRotation_self e₁
  have he_ortho : Orthonormal ℝ ![e₁, e₂] := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j
    · simp [he₁_norm]
    · simp [he_ortho_inner]
    · simp [real_inner_comm, he_ortho_inner]
    · simp [he₂_norm]
  let B : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    basisOfLinearIndependentOfCardEqFinrank he_ortho.linearIndependent
      (by simp)
  have h_repr : ∀ P : EuclideanSpace ℝ (Fin 2),
      P = inner ℝ e₁ P • e₁ + inner ℝ e₂ P • e₂ := by
    intro P
    have hsum := (B.sum_repr P).symm
    simp only [Fin.sum_univ_two, B, coe_basisOfLinearIndependentOfCardEqFinrank,
      Matrix.cons_val_zero, Matrix.cons_val_one] at hsum
    let c₁ := B.repr P 0
    let c₂ := B.repr P 1
    have hc : P = c₁ • e₁ + c₂ • e₂ := hsum
    have hc₁ : inner ℝ e₁ P = c₁ := by
      conv_lhs => rw [hc]
      rw [inner_add_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq,
        he₁_norm, he_ortho_inner]
      ring
    have hc₂ : inner ℝ e₂ P = c₂ := by
      conv_lhs => rw [hc]
      rw [inner_add_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq,
        he₂_norm, show inner ℝ e₂ e₁ = 0 from o.inner_rightAngleRotation_self e₁]
      ring
    rw [hc₁, hc₂]
    exact hc
  have h_norm_sq : ∀ P : EuclideanSpace ℝ (Fin 2),
      ‖P‖ ^ 2 = (inner ℝ e₁ P) ^ 2 + (inner ℝ e₂ P) ^ 2 := by
    intro P
    conv_lhs => rw [h_repr P]
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      he₁_norm, he₂_norm, inner_smul_left, inner_smul_right, he_ortho_inner]
    simp [sq_abs]
  have hy_eq : inner ℝ e₂ (Γ 1) = inner ℝ e₂ (Γ 0) := by
    rw [← sub_eq_zero, ← inner_sub_right]
    change inner ℝ e₂ v₀ = 0
    by_cases hv : v₀ = 0
    · simp [hv]
    · have hv_eq : v₀ = ‖v₀‖ • e₁ := by
        simp only [e₁, dif_neg hv, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv), one_smul]
      rw [hv_eq, inner_smul_right, real_inner_comm, he_ortho_inner, mul_zero]
  let x : ℝ → ℝ := fun t => inner ℝ e₁ (Γ t)
  let y : ℝ → ℝ := fun t => inner ℝ e₂ (Γ t)
  have hx_cont : ContinuousOn x (Set.Icc 0 1) :=
    (continuous_const.inner continuous_id).comp_continuousOn Γ_cts
  have hy_cont : ContinuousOn y (Set.Icc 0 1) :=
    (continuous_const.inner continuous_id).comp_continuousOn Γ_cts
  have hIcc_cpt : IsCompact (Set.Icc (0 : ℝ) 1) := isCompact_Icc
  have hIcc_ne : (Set.Icc (0 : ℝ) 1).Nonempty := ⟨0, by norm_num⟩
  obtain ⟨t₁, ht₁_mem, ht₁_min⟩ := hIcc_cpt.exists_isMinOn hIcc_ne hx_cont
  obtain ⟨t₂, ht₂_mem, ht₂_max⟩ := hIcc_cpt.exists_isMaxOn hIcc_ne hx_cont
  obtain ⟨s₁, hs₁_mem, hs₁_min⟩ := hIcc_cpt.exists_isMinOn hIcc_ne hy_cont
  obtain ⟨s₂, hs₂_mem, hs₂_max⟩ := hIcc_cpt.exists_isMaxOn hIcc_ne hy_cont
  let xmin := x t₁
  let xmax := x t₂
  let ymin := y s₁
  let ymax := y s₂
  let w := xmax - xmin
  let h := ymax - ymin
  have hw_nonneg : 0 ≤ w := sub_nonneg.mpr (ht₁_min ht₂_mem)
  have hh_nonneg : 0 ≤ h := sub_nonneg.mpr (hs₁_min hs₂_mem)
  -- Partition containing {0, t₁, t₂, s₁, s₂, 1}
  let S : Finset ℝ := {0, t₁, t₂, s₁, s₂, 1}
  have hS_sub : ∀ r ∈ S, r ∈ Set.Icc (0 : ℝ) 1 := by
    intro r hr
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (first | exact ht₁_mem | exact ht₂_mem | exact hs₁_mem | exact hs₂_mem | norm_num)
  have h0_mem : (0 : ℝ) ∈ S := by simp [S]
  have h1_mem : (1 : ℝ) ∈ S := by simp [S]
  have ht₁_S : t₁ ∈ S := by simp [S]
  have ht₂_S : t₂ ∈ S := by simp [S]
  have hs₁_S : s₁ ∈ S := by simp [S]
  have hs₂_S : s₂ ∈ S := by simp [S]
  let u₀ := S.orderIsoOfFin rfl
  let n := S.card - 1
  have hS_pos : 0 < S.card := Finset.card_pos.mpr ⟨0, h0_mem⟩
  have hn_add : n + 1 = S.card := Nat.sub_add_cancel hS_pos
  let u : ℕ → ℝ := fun i => if hi : i < S.card then (u₀ ⟨i, hi⟩ : ℝ) else 1
  have hu_mono : Monotone u := by
    intro i j hij
    dsimp [u]
    split_ifs with hi hj hj
    · exact u₀.monotone (Fin.mk_le_mk.mpr hij)
    · exact (hS_sub _ (u₀ ⟨i, hi⟩).2).2
    · omega
    · exact le_rfl
  have hu_mem : ∀ i : ℕ, u i ∈ Set.Icc (0 : ℝ) 1 := by
    intro i
    dsimp [u]
    split_ifs with hi
    · exact hS_sub _ (u₀ ⟨i, hi⟩).2
    · norm_num
  have h_sum_edist : ∑ i ∈ Finset.range n, edist (Γ (u (i + 1))) (Γ (u i)) ≤ 1 := by
    rw [← hΓ]
    exact eVariationOn.sum_le hu_mono hu_mem
  have h_sum_dist : ∑ i ∈ Finset.range n, dist (Γ (u (i + 1))) (Γ (u i)) ≤ 1 := by
    have h_fin : ∀ i ∈ Finset.range n, edist (Γ (u (i + 1))) (Γ (u i)) ≠ ⊤ := fun _ _ => edist_ne_top _ _
    have h1 := ENNReal.toReal_mono (by norm_num) h_sum_edist
    rw [ENNReal.toReal_sum h_fin] at h1
    simpa [dist_edist] using h1
  let vec : ℕ → EuclideanSpace ℝ (Fin 2) := fun i =>
    !₂[|x (u (i + 1)) - x (u i)|, |y (u (i + 1)) - y (u i)|]
  have hvec_norm : ∀ i, ‖vec i‖ = dist (Γ (u (i + 1))) (Γ (u i)) := by
    intro i
    rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg (vec i)),
      ← Real.sqrt_sq (norm_nonneg (Γ (u (i + 1)) - Γ (u i)))]
    congr 1
    rw [h_norm_sq (Γ (u (i + 1)) - Γ (u i))]
    have hx_sub : inner ℝ e₁ (Γ (u (i + 1)) - Γ (u i)) = x (u (i + 1)) - x (u i) :=
      inner_sub_right _ _ _
    have hy_sub : inner ℝ e₂ (Γ (u (i + 1)) - Γ (u i)) = y (u (i + 1)) - y (u i) :=
      inner_sub_right _ _ _
    rw [hx_sub, hy_sub, EuclideanSpace.norm_sq_eq]
    simp [vec, Fin.sum_univ_two, sq_abs]
  have hsum_norm : ‖∑ i ∈ Finset.range n, vec i‖ ≤ 1 := by
    calc ‖∑ i ∈ Finset.range n, vec i‖
        ≤ ∑ i ∈ Finset.range n, ‖vec i‖ := norm_sum_le _ _
      _ = ∑ i ∈ Finset.range n, dist (Γ (u (i + 1))) (Γ (u i)) := by simp only [hvec_norm]
      _ ≤ 1 := h_sum_dist
  have h_idx : ∀ r ∈ S, ∃ i ≤ n, u i = r := by
    intro r hr
    obtain ⟨j, hj⟩ := u₀.surjective ⟨r, hr⟩
    refine ⟨j.1, by omega, ?_⟩
    simp [u, j.2, hj]
  have hu0 : u 0 = 0 := by
    obtain ⟨i, _, hi⟩ := h_idx 0 h0_mem
    have hle : u 0 ≤ u i := hu_mono (Nat.zero_le i)
    have hge : 0 ≤ u 0 := (hu_mem 0).1
    linarith
  have hun : u n = 1 := by
    obtain ⟨i, hi_le, hi⟩ := h_idx 1 h1_mem
    have hle : u i ≤ u n := hu_mono hi_le
    have hge : u n ≤ 1 := (hu_mem n).2
    linarith
  have hw_le : w ≤ ∑ i ∈ Finset.range n, |x (u (i + 1)) - x (u i)| := by
    obtain ⟨i₁, hi₁, h_i₁⟩ := h_idx t₁ ht₁_S
    obtain ⟨i₂, hi₂, h_i₂⟩ := h_idx t₂ ht₂_S
    rcases le_total i₁ i₂ with h12 | h21
    · calc w = |x (u i₂) - x (u i₁)| := by rw [h_i₁, h_i₂, abs_of_nonneg hw_nonneg]
        _ ≤ ∑ k ∈ Finset.range n, |x (u (k + 1)) - x (u k)| :=
            abs_sub_le_sum_range (fun k => x (u k)) h12 hi₂
    · calc w = |x (u i₁) - x (u i₂)| := by
            rw [h_i₁, h_i₂, abs_sub_comm, abs_of_nonneg hw_nonneg]
        _ ≤ ∑ k ∈ Finset.range n, |x (u (k + 1)) - x (u k)| :=
            abs_sub_le_sum_range (fun k => x (u k)) h21 hi₁
  have h2h_le : 2 * h ≤ ∑ i ∈ Finset.range n, |y (u (i + 1)) - y (u i)| := by
    obtain ⟨j₁, hj₁, h_j₁⟩ := h_idx s₁ hs₁_S
    obtain ⟨j₂, hj₂, h_j₂⟩ := h_idx s₂ hs₂_S
    have hy0_min : ymin ≤ y 0 := hs₁_min (by norm_num)
    have hy0_max : y 0 ≤ ymax := hs₂_max (by norm_num)
    have h_split : ∀ a b : ℕ, a ≤ b → b ≤ n →
        |y (u a) - y (u 0)| + |y (u b) - y (u a)| + |y (u n) - y (u b)| ≤
          ∑ k ∈ Finset.range n, |y (u (k + 1)) - y (u k)| := by
      intro a b hab hbn
      have hA : |y (u a) - y (u 0)| ≤ ∑ k ∈ Finset.Ico 0 a, |y (u (k + 1)) - y (u k)| := by
        rw [← sum_Ico_sub (fun k => y (u k)) (Nat.zero_le a)]
        exact Finset.abs_sum_le_sum_abs _ _
      have hB : |y (u b) - y (u a)| ≤ ∑ k ∈ Finset.Ico a b, |y (u (k + 1)) - y (u k)| := by
        rw [← sum_Ico_sub (fun k => y (u k)) hab]
        exact Finset.abs_sum_le_sum_abs _ _
      have hC : |y (u n) - y (u b)| ≤ ∑ k ∈ Finset.Ico b n, |y (u (k + 1)) - y (u k)| := by
        rw [← sum_Ico_sub (fun k => y (u k)) hbn]
        exact Finset.abs_sum_le_sum_abs _ _
      have hsum_eq : (∑ k ∈ Finset.Ico 0 a, |y (u (k + 1)) - y (u k)|) +
          (∑ k ∈ Finset.Ico a b, |y (u (k + 1)) - y (u k)|) +
          (∑ k ∈ Finset.Ico b n, |y (u (k + 1)) - y (u k)|) =
          ∑ k ∈ Finset.range n, |y (u (k + 1)) - y (u k)| := by
        rw [Finset.sum_Ico_consecutive _ (Nat.zero_le a) hab,
          Finset.sum_Ico_consecutive _ (Nat.zero_le b) hbn, Nat.Ico_zero_eq_range]
      linarith
    rcases le_total j₁ j₂ with h12 | h21
    · have hle := h_split j₁ j₂ h12 hj₂
      rw [hu0, hun, h_j₁, h_j₂] at hle
      have ha1 : |ymin - y 0| = y 0 - ymin := abs_of_nonpos (sub_nonpos.mpr hy0_min) |>.trans (neg_sub _ _)
      have ha2 : |ymax - ymin| = ymax - ymin := abs_of_nonneg hh_nonneg
      have ha3 : |y 1 - ymax| = ymax - y 0 := by
        have hy1_eq : y 1 = y 0 := hy_eq
        rw [hy1_eq]
        exact (abs_of_nonpos (sub_nonpos.mpr hy0_max)).trans (neg_sub _ _)
      linarith
    · have hle := h_split j₂ j₁ h21 hj₁
      rw [hu0, hun, h_j₁, h_j₂] at hle
      have ha1 : |ymax - y 0| = ymax - y 0 := abs_of_nonneg (sub_nonneg.mpr hy0_max)
      have ha2 : |ymin - ymax| = ymax - ymin := by rw [abs_sub_comm, abs_of_nonneg hh_nonneg]
      have ha3 : |y 1 - ymin| = y 0 - ymin := by
        have hy1_eq : y 1 = y 0 := hy_eq
        rw [hy1_eq]
        exact abs_of_nonneg (sub_nonneg.mpr hy0_min)
      linarith
  have hw2_4h2 : w ^ 2 + (2 * h) ^ 2 ≤ 1 := by
    have hnorm_sq_le : ‖∑ i ∈ Finset.range n, vec i‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (∑ i ∈ Finset.range n, vec i)]
    rw [EuclideanSpace.norm_sq_eq] at hnorm_sq_le
    simp only [Fin.sum_univ_two] at hnorm_sq_le
    have h0 : (∑ i ∈ Finset.range n, vec i) 0 = ∑ i ∈ Finset.range n, |x (u (i + 1)) - x (u i)| := by
      simp [vec]
    have h1 : (∑ i ∈ Finset.range n, vec i) 1 = ∑ i ∈ Finset.range n, |y (u (i + 1)) - y (u i)| := by
      simp [vec]
    rw [h0, h1] at hnorm_sq_le
    simp only [Real.norm_eq_abs, sq_abs] at hnorm_sq_le
    have hsq1 : w ^ 2 ≤ (∑ i ∈ Finset.range n, |x (u (i + 1)) - x (u i)|) ^ 2 := by nlinarith
    have hsq2 : (2 * h) ^ 2 ≤ (∑ i ∈ Finset.range n, |y (u (i + 1)) - y (u i)|) ^ 2 := by nlinarith
    linarith
  have hwh_le : w * h ≤ 1 / 4 := by
    have hsq : 0 ≤ (w - 2 * h) ^ 2 := sq_nonneg _
    have hid : (w - 2 * h) ^ 2 = w ^ 2 + (2 * h) ^ 2 - 4 * (w * h) := by ring
    linarith only [hsq, hid, hw2_4h2]
  have hh_le_half : h ≤ 1 / 2 := by
    have hsq : 0 ≤ w ^ 2 := sq_nonneg w
    have h2 : (2 * h) ^ 2 ≤ 1 ^ 2 := by linarith only [hw2_4h2, hsq]
    have h3 : (2 * h) ≤ 1 := (abs_le_of_sq_le_sq' h2 (by norm_num)).2
    linarith only [h3]
  let w' : ℝ := max w (1 / 2)
  let h' : ℝ := 1 / (4 * w')
  have hw'_pos : 0 < w' := lt_of_lt_of_le (by norm_num) (le_max_right w (1 / 2))
  have hh'_pos : 0 < h' := div_pos one_pos (mul_pos (by norm_num) hw'_pos)
  have hw_le_w' : w ≤ w' := le_max_left w (1 / 2)
  have hh_le_h' : h ≤ h' := by
    by_cases hw_half : w ≤ 1 / 2
    · have hw'_eq : w' = 1 / 2 := max_eq_right hw_half
      rw [show h' = 1 / 2 by simp [h', hw'_eq]; norm_num]
      exact hh_le_half
    · have hw'_eq : w' = w := max_eq_left (le_of_lt (not_le.mp hw_half))
      have hw_pos : 0 < w := by linarith only [not_le.mp hw_half]
      dsimp [h']
      rw [hw'_eq, le_div_iff₀ (mul_pos (by norm_num) hw_pos)]
      linarith only [hwh_le]
  have hwh' : w' * h' = 1 / 4 := by
    dsimp [h']
    field_simp [hw'_pos.ne']
  let a : EuclideanSpace ℝ (Fin 2) := xmin • e₁ + ymin • e₂
  let b : EuclideanSpace ℝ (Fin 2) := xmin • e₁ + (ymin + h') • e₂
  let c : EuclideanSpace ℝ (Fin 2) := (xmin + w') • e₁ + (ymin + h') • e₂
  let d : EuclideanSpace ℝ (Fin 2) := (xmin + w') • e₁ + ymin • e₂
  refine ⟨a, b, c, d, ?_, ?_, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    let α := (x t - xmin) / w'
    let β := (y t - ymin) / h'
    have hα0 : 0 ≤ α := div_nonneg (sub_nonneg.mpr (ht₁_min ht)) hw'_pos.le
    have hα1 : α ≤ 1 := (div_le_one hw'_pos).mpr ((sub_le_sub_right (ht₂_max ht) xmin).trans hw_le_w')
    have hβ0 : 0 ≤ β := div_nonneg (sub_nonneg.mpr (hs₁_min ht)) hh'_pos.le
    have hβ1 : β ≤ 1 := (div_le_one hh'_pos).mpr ((sub_le_sub_right (hs₂_max ht) ymin).trans hh_le_h')
    have h_comb : Γ t = ((1 - α) * (1 - β)) • a + ((1 - α) * β) • b +
        (α * β) • c + (α * (1 - β)) • d := by
      rw [h_repr (Γ t)]
      have hx_eq : x t = xmin + α * w' := by
        dsimp [α]; field_simp [hw'_pos.ne']; ring
      have hy_eq' : y t = ymin + β * h' := by
        dsimp [β]; field_simp [hh'_pos.ne']; ring
      change x t • e₁ + y t • e₂ = _
      rw [hx_eq, hy_eq']
      dsimp [a, b, c, d]
      module
    rw [h_comb]
    have ha_mem : a ∈ convexHull ℝ {a, b, c, d} := subset_convexHull ℝ _ (by simp)
    have hb_mem : b ∈ convexHull ℝ {a, b, c, d} := subset_convexHull ℝ _ (by simp)
    have hc_mem : c ∈ convexHull ℝ {a, b, c, d} := subset_convexHull ℝ _ (by simp)
    have hd_mem : d ∈ convexHull ℝ {a, b, c, d} := subset_convexHull ℝ _ (by simp)
    have hconv := convex_convexHull ℝ {a, b, c, d}
    have h1 := hconv ha_mem hb_mem (sub_nonneg.mpr hβ1) hβ0 (by ring)
    have h2 := hconv hd_mem hc_mem (sub_nonneg.mpr hβ1) hβ0 (by ring)
    have h3 := hconv h1 h2 (sub_nonneg.mpr hα1) hα0 (by ring)
    convert h3 using 1
    module
  · have h_ab : dist a b = h' := by
      rw [dist_eq_norm]
      have : a - b = (-h') • e₂ := by dsimp [a, b]; module
      rw [this, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hh'_pos, he₂_norm, mul_one]
    have h_bc : dist b c = w' := by
      rw [dist_eq_norm]
      have : b - c = (-w') • e₁ := by dsimp [b, c]; module
      rw [this, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hw'_pos, he₁_norm, mul_one]
    rw [h_ab, h_bc, mul_comm, hwh']
  · have h_ang_e₁_e₂ : o.oangle e₁ e₂ = ↑(π / 2) := oangle_rightAngleRotation_self o he₁_ne
    have h_ang_e₂_neg_e₁ : o.oangle e₂ (-e₁) = ↑(π / 2) := by
      have : -e₁ = o.rightAngleRotation e₂ := (o.rightAngleRotation_rightAngleRotation e₁).symm
      rw [this]
      exact oangle_rightAngleRotation_self o he₂_ne
    have h_ang_neg_e₁_neg_e₂ : o.oangle (-e₁) (-e₂) = ↑(π / 2) := by
      rw [o.oangle_neg_left he₁_ne (neg_ne_zero.mpr he₂_ne),
        o.oangle_neg_right he₁_ne he₂_ne, h_ang_e₁_e₂, add_assoc, ← Real.Angle.coe_add,
        show π + π = 2 * π by ring, Real.Angle.coe_two_pi, add_zero]
    have h_ang_neg_e₂_e₁ : o.oangle (-e₂) e₁ = ↑(π / 2) := by
      have : e₁ = o.rightAngleRotation (-e₂) := by
        rw [map_neg]
        change e₁ = -o.rightAngleRotation (o.rightAngleRotation e₁)
        rw [o.rightAngleRotation_rightAngleRotation, neg_neg]
      conv_rhs => rw [← oangle_rightAngleRotation_self o (neg_ne_zero.mpr he₂_ne)]
      rw [← this]
    have ha_b : a -ᵥ b = h' • (-e₂) := by dsimp [a, b]; module
    have hc_b : c -ᵥ b = w' • e₁ := by dsimp [c, b]; module
    have hb_c : b -ᵥ c = w' • (-e₁) := by dsimp [b, c]; module
    have hd_c : d -ᵥ c = h' • (-e₂) := by dsimp [d, c]; module
    have hc_d : c -ᵥ d = h' • e₂ := by dsimp [c, d]; module
    have ha_d : a -ᵥ d = w' • (-e₁) := by dsimp [a, d]; module
    have hd_a : d -ᵥ a = w' • e₁ := by dsimp [d, a]; module
    have hb_a : b -ᵥ a = h' • e₂ := by dsimp [b, a]; module
    refine ⟨?_, ?_, ?_, ?_⟩
    · change o.oangle (a -ᵥ b) (c -ᵥ b) = ↑(π / 2)
      rw [ha_b, hc_b, o.oangle_smul_left_of_pos _ _ hh'_pos, o.oangle_smul_right_of_pos _ _ hw'_pos]
      exact h_ang_neg_e₂_e₁
    · change o.oangle (b -ᵥ c) (d -ᵥ c) = ↑(π / 2)
      rw [hb_c, hd_c, o.oangle_smul_left_of_pos _ _ hw'_pos, o.oangle_smul_right_of_pos _ _ hh'_pos]
      exact h_ang_neg_e₁_neg_e₂
    · change o.oangle (c -ᵥ d) (a -ᵥ d) = ↑(π / 2)
      rw [hc_d, ha_d, o.oangle_smul_left_of_pos _ _ hh'_pos, o.oangle_smul_right_of_pos _ _ hw'_pos]
      exact h_ang_e₂_neg_e₁
    · change o.oangle (d -ᵥ a) (b -ᵥ a) = ↑(π / 2)
      rw [hd_a, hb_a, o.oangle_smul_left_of_pos _ _ hw'_pos, o.oangle_smul_right_of_pos _ _ hh'_pos]
      exact h_ang_e₁_e₂

end Thsis.Unit68
