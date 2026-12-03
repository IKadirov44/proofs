import Statements.PutnamBench.Putnam1963A6

open Topology Filter
open PutnamBench

namespace Thsis.Unit12

private lemma ellipse_eq_quad (F1 F2 H : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (hr : r > dist F1 F2) :
    dist F1 H + dist F2 H = r ↔
      (r ^ 2 - dist F1 H ^ 2 + dist F2 H ^ 2) ^ 2 - 4 * r ^ 2 * dist F2 H ^ 2 = 0 := by
  set d1 := dist F1 H
  set d2 := dist F2 H
  have hd1 : 0 ≤ d1 := dist_nonneg
  have hd2 : 0 ≤ d2 := dist_nonneg
  have hr0 : 0 < r := lt_of_le_of_lt dist_nonneg hr
  have h_tri1 : d1 - d2 < r := by
    have := dist_triangle F1 F2 H
    linarith
  have h_tri2 : d2 - d1 < r := by
    have := dist_triangle F2 F1 H
    linarith [dist_comm F2 F1]
  have h_factor : (r ^ 2 - d1 ^ 2 + d2 ^ 2) ^ 2 - 4 * r ^ 2 * d2 ^ 2 =
      -(d1 + d2 - r) * (d1 + d2 + r) * (d1 - d2 + r) * (r - (d1 - d2)) := by ring
  rw [h_factor]
  constructor
  · intro h; rw [h]; ring
  · intro h
    have h1 : 0 < d1 + d2 + r := by linarith
    have h2 : 0 < d1 - d2 + r := by linarith
    have h3 : 0 < r - (d1 - d2) := by linarith
    rcases mul_eq_zero.mp h with h12 | h34
    · rcases mul_eq_zero.mp h12 with h1' | h2'
      · rcases mul_eq_zero.mp h1' with h0 | hpos
        · linarith
        · linarith
      · linarith
    · linarith

private lemma quad_poly_coord (F1 F2 M e1 e2 : EuclideanSpace ℝ (Fin 2)) (r : ℝ)
    (he_orth : inner ℝ e1 e2 = 0) (he_norm_sq : ‖e2‖ ^ 2 = ‖e1‖ ^ 2) :
    ∃ a b c d e f : ℝ, ∀ x y : ℝ,
      (r ^ 2 - dist F1 (M + x • e1 + y • e2) ^ 2 + dist F2 (M + x • e1 + y • e2) ^ 2) ^ 2 -
        4 * r ^ 2 * dist F2 (M + x • e1 + y • e2) ^ 2 =
        a * x ^ 2 + b * x * y + c * y ^ 2 + d * x + e * y + f := by
  have hg_expand : ∀ F (x y : ℝ), dist F (M + x • e1 + y • e2) ^ 2 =
      ‖e1‖ ^ 2 * x ^ 2 + ‖e1‖ ^ 2 * y ^ 2 +
        2 * inner ℝ (M - F) e1 * x + 2 * inner ℝ (M - F) e2 * y + dist F M ^ 2 := by
    intro F x y
    rw [dist_eq_norm, dist_eq_norm]
    have h_sub : F - (M + x • e1 + y • e2) = (F - M) - (x • e1 + y • e2) := by abel
    rw [h_sub, norm_sub_sq_real, norm_add_sq_real]
    simp only [inner_add_right, inner_smul_left, inner_smul_right, he_orth,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, he_norm_sq, mul_zero, add_zero]
    have hMF1 : inner ℝ (F - M) e1 = -inner ℝ (M - F) e1 := by
      rw [← neg_sub M F, inner_neg_left]
    have hMF2 : inner ℝ (F - M) e2 = -inner ℝ (M - F) e2 := by
      rw [← neg_sub M F, inner_neg_left]
    rw [hMF1, hMF2]
    have hFM : ‖F - M‖ ^ 2 = ‖M - F‖ ^ 2 := by rw [norm_sub_rev]
    rw [hFM]
    ring
  refine ⟨(2 * (inner ℝ (M - F2) e1 - inner ℝ (M - F1) e1)) ^ 2 - 4 * r ^ 2 * ‖e1‖ ^ 2,
    2 * (2 * (inner ℝ (M - F2) e1 - inner ℝ (M - F1) e1)) *
      (2 * (inner ℝ (M - F2) e2 - inner ℝ (M - F1) e2)),
    (2 * (inner ℝ (M - F2) e2 - inner ℝ (M - F1) e2)) ^ 2 - 4 * r ^ 2 * ‖e1‖ ^ 2,
    2 * (r ^ 2 - dist F1 M ^ 2 + dist F2 M ^ 2) *
        (2 * (inner ℝ (M - F2) e1 - inner ℝ (M - F1) e1)) -
      4 * r ^ 2 * (2 * inner ℝ (M - F2) e1),
    2 * (r ^ 2 - dist F1 M ^ 2 + dist F2 M ^ 2) *
        (2 * (inner ℝ (M - F2) e2 - inner ℝ (M - F1) e2)) -
      4 * r ^ 2 * (2 * inner ℝ (M - F2) e2),
    (r ^ 2 - dist F1 M ^ 2 + dist F2 M ^ 2) ^ 2 - 4 * r ^ 2 * dist F2 M ^ 2,
    fun x y => ?_⟩
  rw [hg_expand F1 x y, hg_expand F2 x y]
  ring

private lemma aff_pair_of_collinear (R X Y : EuclideanSpace ℝ (Fin 2))
    (hXY : X ≠ Y) (hcol : Collinear ℝ {R, X, Y}) :
    ∃ t1 t2 : ℝ, t1 + t2 = 1 ∧ R = t1 • X + t2 • Y := by
  rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol
  rcases hcol with ⟨p0, v, hv⟩
  obtain ⟨rR, hrR⟩ := hv R (by simp)
  obtain ⟨rX, hrX⟩ := hv X (by simp)
  obtain ⟨rY, hrY⟩ := hv Y (by simp)
  have hrXY : rX ≠ rY := by
    intro h; apply hXY; rw [hrX, hrY, h]
  let t2 := (rR - rX) / (rY - rX)
  refine ⟨1 - t2, t2, by ring, ?_⟩
  rw [hrR, hrX, hrY]
  simp only [vadd_eq_add]
  have h_coeff : rR = (1 - t2) * rX + t2 * rY := by
    dsimp only [t2]
    field_simp [sub_ne_zero.mpr hrXY.symm]
    ring
  ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [h_coeff]
  ring

private lemma lin_indep_orth (e1 e2 : EuclideanSpace ℝ (Fin 2))
    (he1_norm_pos : 0 < ‖e1‖) (he_orth : inner ℝ e1 e2 = 0) (he_norm_sq : ‖e2‖ ^ 2 = ‖e1‖ ^ 2)
    (c1 c2 : ℝ) (h : c1 • e1 + c2 • e2 = 0) : c1 = 0 ∧ c2 = 0 := by
  have h1 : inner ℝ e1 (c1 • e1 + c2 • e2) = 0 := by rw [h, inner_zero_right]
  rw [inner_add_right, inner_smul_right, inner_smul_right, he_orth, mul_zero, add_zero,
    real_inner_self_eq_norm_sq] at h1
  have hc1 : c1 = 0 := (mul_eq_zero.mp h1).resolve_right (sq_pos_of_pos he1_norm_pos).ne'
  rw [hc1, zero_smul, zero_add] at h
  have h2 : inner ℝ e2 (c2 • e2) = 0 := by rw [h, inner_zero_right]
  rw [inner_smul_right, real_inner_self_eq_norm_sq, he_norm_sq] at h2
  have hc2 : c2 = 0 := (mul_eq_zero.mp h2).resolve_right (sq_pos_of_pos he1_norm_pos).ne'
  exact ⟨hc1, hc2⟩

private lemma intercept_of_collinear (M e1 e2 R X Y : EuclideanSpace ℝ (Fin 2))
    (he1_norm_pos : 0 < ‖e1‖) (he_orth : inner ℝ e1 e2 = 0) (he_norm_sq : ‖e2‖ ^ 2 = ‖e1‖ ^ 2)
    (xX yX xY yY r_coord : ℝ)
    (hXY : X ≠ Y) (hyX_ne : yX ≠ 0)
    (hX_eq : X = M + xX • e1 + yX • e2) (hY_eq : Y = M + xY • e1 + yY • e2)
    (hR_eq : R = M + r_coord • e1) (hR_col : Collinear ℝ {R, X, Y}) :
    yX ≠ yY ∧ r_coord * (yY - yX) = xX * yY - xY * yX := by
  obtain ⟨t1, t2, ht12, hR_comb⟩ := aff_pair_of_collinear R X Y hXY hR_col
  have h_diff : (t1 * xX + t2 * xY - r_coord) • e1 + (t1 * yX + t2 * yY) • e2 = 0 := by
    have h1 : M + r_coord • e1 = t1 • (M + xX • e1 + yX • e2) + t2 • (M + xY • e1 + yY • e2) := by
      rw [← hR_eq, ← hX_eq, ← hY_eq, hR_comb]
    ext i
    have hi := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) => v i) h1
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul] at hi ⊢
    have hM_comb : t1 * M i + t2 * M i = M i := by
      calc t1 * M i + t2 * M i = (t1 + t2) * M i := by ring
        _ = 1 * M i := by rw [ht12]
        _ = M i := one_mul _
    linarith
  obtain ⟨hc1, hc2⟩ := lin_indep_orth e1 e2 he1_norm_pos he_orth he_norm_sq _ _ h_diff
  have hy_ne : yX ≠ yY := by
    intro hy_eq
    rw [hy_eq] at hc2
    have : (t1 + t2) * yY = 0 := by linarith
    rw [ht12, one_mul] at this
    exact hyX_ne (hy_eq.trans this)
  refine ⟨hy_ne, ?_⟩
  have hr_eq : r_coord = t1 * xX + t2 * xY := by linarith
  rw [hr_eq]
  have ht1_eq : t1 = 1 - t2 := by linarith
  have ht2_eq : t2 * (yY - yX) = -yX := by rw [ht1_eq] at hc2; linarith
  calc (t1 * xX + t2 * xY) * (yY - yX)
      = (1 - t2) * xX * (yY - yX) + xY * (t2 * (yY - yX)) := by rw [ht1_eq]; ring
    _ = xX * (yY - yX) - xX * (t2 * (yY - yX)) + xY * (t2 * (yY - yX)) := by ring
    _ = xX * (yY - yX) - xX * (-yX) + xY * (-yX) := by rw [ht2_eq]
    _ = xX * yY - xY * yX := by ring

private lemma on_line_of_quad (M e1 e2 U V : EuclideanSpace ℝ (Fin 2))
    (E : Set (EuclideanSpace ℝ (Fin 2)))
    (Qfn : EuclideanSpace ℝ (Fin 2) → ℝ)
    (he1_norm_pos : 0 < ‖e1‖) (he_orth : inner ℝ e1 e2 = 0) (he_norm_sq : ‖e2‖ ^ 2 = ‖e1‖ ^ 2)
    (h_coord : ∀ H : EuclideanSpace ℝ (Fin 2), ∃ x y : ℝ, H = M + x • e1 + y • e2)
    (hE_iff : ∀ H, H ∈ E ↔ Qfn H = 0)
    (a b c d e f : ℝ)
    (hQ_eq : ∀ x y : ℝ, Qfn (M + x • e1 + y • e2) = a * x ^ 2 + b * x * y + c * y ^ 2 + d * x + e * y + f)
    (hd0 : d = 0) (hf_eq : f = -a)
    (hU_xy : U = M + (1 : ℝ) • e1 + (0 : ℝ) • e2)
    (hV_xy : V = M + (-1 : ℝ) • e1 + (0 : ℝ) • e2)
    (ha_ne : a ≠ 0) (hM_not_E : M ∉ E)
    (X Y : EuclideanSpace ℝ (Fin 2))
    (hX : X ∈ E) (hY : Y ∈ E) (hXY : X ≠ Y)
    (hM_seg : M ∈ segment ℝ X Y) (h_seg_ne : segment ℝ X Y ≠ segment ℝ U V) :
    ∃ α xX yX xY yY : ℝ,
      X = M + xX • e1 + yX • e2 ∧ Y = M + xY • e1 + yY • e2 ∧
      xX = α * yX ∧ xY = α * yY ∧ yX ≠ 0 ∧ yY ≠ 0 ∧ yX ≠ yY ∧
      1 / yX + 1 / yY = e / a ∧
      (∀ y, (a * α ^ 2 + b * α + c) * y ^ 2 + e * y - a = 0 ↔ y = yX ∨ y = yY) := by
  obtain ⟨xX, yX, hX_eq⟩ := h_coord X
  obtain ⟨xY, yY, hY_eq⟩ := h_coord Y
  rw [segment_eq_image] at hM_seg
  rcases hM_seg with ⟨t, ⟨ht0, ht1⟩, ht_eq⟩
  have hX_ne_M : X ≠ M := fun h => hM_not_E (h ▸ hX)
  have hY_ne_M : Y ≠ M := fun h => hM_not_E (h ▸ hY)
  have ht0_lt : 0 < t := by
    rcases eq_or_lt_of_le ht0 with rfl | h
    · simp at ht_eq; exact absurd ht_eq hX_ne_M
    · exact h
  have ht1_lt : t < 1 := by
    rcases eq_or_lt_of_le ht1 with rfl | h
    · simp at ht_eq; exact absurd ht_eq hY_ne_M
    · exact h
  have h_xy_comb : (1 - t) * xX + t * xY = 0 ∧ (1 - t) * yX + t * yY = 0 := by
    apply lin_indep_orth e1 e2 he1_norm_pos he_orth he_norm_sq
    have h1 : (1 - t) • X + t • Y = M := by
      simpa [AffineMap.lineMap_apply_module] using ht_eq
    have h2 : (1 - t) • X + t • Y =
        M + ((1 - t) * xX + t * xY) • e1 + ((1 - t) * yX + t * yY) • e2 := by
      rw [hX_eq, hY_eq]
      ext i
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [h1] at h2
    have h3 := sub_eq_zero.mpr h2.symm
    ext i
    have hi := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) => v i) h3
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul] at hi ⊢
    linarith
  have hyX_ne : yX ≠ 0 := by
    intro hy0
    have hyY0 : yY = 0 := by
      have := h_xy_comb.2
      rw [hy0, mul_zero, zero_add] at this
      exact (mul_eq_zero.mp this).resolve_left ht0_lt.ne'
    have hxX_sq : xX = 1 ∨ xX = -1 := by
      have h := (hE_iff X).mp hX
      rw [hX_eq, hy0, hQ_eq, hd0, hf_eq] at h
      have h1 : a * (xX ^ 2 - 1) = 0 := by linarith
      have h2 := (mul_eq_zero.mp h1).resolve_left ha_ne
      have h3 : (xX - 1) * (xX + 1) = 0 := by linarith
      rcases mul_eq_zero.mp h3 with h4 | h4
      · left; linarith
      · right; linarith
    have hxY_sq : xY = 1 ∨ xY = -1 := by
      have h := (hE_iff Y).mp hY
      rw [hY_eq, hyY0, hQ_eq, hd0, hf_eq] at h
      have h1 : a * (xY ^ 2 - 1) = 0 := by linarith
      have h2 := (mul_eq_zero.mp h1).resolve_left ha_ne
      have h3 : (xY - 1) * (xY + 1) = 0 := by linarith
      rcases mul_eq_zero.mp h3 with h4 | h4
      · left; linarith
      · right; linarith
    have hX_UV : X = U ∨ X = V := by
      rcases hxX_sq with rfl | rfl
      · left; rw [hX_eq, hy0, hU_xy]
      · right; rw [hX_eq, hy0, hV_xy]
    have hY_UV : Y = U ∨ Y = V := by
      rcases hxY_sq with rfl | rfl
      · left; rw [hY_eq, hyY0, hU_xy]
      · right; rw [hY_eq, hyY0, hV_xy]
    rcases hX_UV with hXU | hXV <;> rcases hY_UV with hYU | hYV
    · exact hXY (hXU.trans hYU.symm)
    · exact h_seg_ne (by rw [hXU, hYV])
    · exact h_seg_ne (by rw [hXV, hYU, segment_symm ℝ V U])
    · exact hXY (hXV.trans hYV.symm)
  have hyY_ne : yY ≠ 0 := by
    intro hy0
    have := h_xy_comb.2
    rw [hy0, mul_zero, add_zero] at this
    exact hyX_ne ((mul_eq_zero.mp this).resolve_left (sub_pos.mpr ht1_lt).ne')
  let α := xX / yX
  have hxX_eq : xX = α * yX := (div_mul_cancel₀ xX hyX_ne).symm
  have hxY_eq : xY = α * yY := by
    have h1 := h_xy_comb.1
    have h2 := h_xy_comb.2
    rw [hxX_eq] at h1
    have h3 : t * (xY - α * yY) = ((1 - t) * (α * yX) + t * xY) - α * ((1 - t) * yX + t * yY) := by ring
    rw [h1, h2, mul_zero, sub_zero] at h3
    exact sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left ht0_lt.ne')
  have hy_ne : yX ≠ yY := by
    intro hy_eq
    apply hXY
    rw [hX_eq, hY_eq, hxX_eq, hxY_eq, hy_eq]
  have hqX : (a * α ^ 2 + b * α + c) * yX ^ 2 + e * yX - a = 0 := by
    have h := (hE_iff X).mp hX
    rw [hX_eq, hxX_eq, hQ_eq, hd0, hf_eq] at h
    linarith
  have hqY : (a * α ^ 2 + b * α + c) * yY ^ 2 + e * yY - a = 0 := by
    have h := (hE_iff Y).mp hY
    rw [hY_eq, hxY_eq, hQ_eq, hd0, hf_eq] at h
    linarith
  set A0 := a * α ^ 2 + b * α + c
  have h_vieta : 1 / yX + 1 / yY = e / a := by
    have h_sub : A0 * (yX ^ 2 - yY ^ 2) + e * (yX - yY) = 0 := by linarith
    have h_fac : (yX - yY) * (A0 * (yX + yY) + e) = 0 := by linarith
    have h_lin : A0 * (yX + yY) + e = 0 := (mul_eq_zero.mp h_fac).resolve_left (sub_ne_zero.mpr hy_ne)
    have h_prod : A0 * (yX * yY) = -a := by
      have : A0 * yX * yY + a = 0 := by
        have h1 : A0 * yX ^ 2 + e * yX - a = 0 := hqX
        have h2 : A0 * (yX + yY) + e = 0 := h_lin
        nlinarith
      linarith
    field_simp [hyX_ne, hyY_ne, ha_ne]
    have h_id : (yY + yX) * a - e * (yX * yY) =
        -(yX * yY) * (A0 * (yX + yY) + e) + (yX + yY) * (A0 * (yX * yY) + a) := by ring
    rw [h_lin, h_prod] at h_id
    linarith
  have h_roots : ∀ y, A0 * y ^ 2 + e * y - a = 0 ↔ y = yX ∨ y = yY := by
    intro y
    constructor
    · intro hy
      have h1 : A0 * (y ^ 2 - yX ^ 2) + e * (y - yX) = 0 := by linarith
      have h2 : (y - yX) * (A0 * (y + yX) + e) = 0 := by linarith
      rcases mul_eq_zero.mp h2 with hy1 | hy2
      · left; exact sub_eq_zero.mp hy1
      · right
        have h_lin : A0 * (yX + yY) + e = 0 := by
          have h_fac : (yX - yY) * (A0 * (yX + yY) + e) = 0 := by linarith
          exact (mul_eq_zero.mp h_fac).resolve_left (sub_ne_zero.mpr hy_ne)
        have hA0_ne : A0 ≠ 0 := by
          intro hA0
          rw [hA0, zero_mul, zero_add] at hqX hqY
          have : e * (yX - yY) = 0 := by linarith
          have he0 : e = 0 := (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr hy_ne)
          rw [he0, zero_mul, zero_sub] at hqX
          exact ha_ne (neg_eq_zero.mp hqX)
        have : A0 * (y - yY) = 0 := by linarith
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hA0_ne)
    · rintro (rfl | rfl)
      · exact hqX
      · exact hqY
  exact ⟨α, xX, yX, xY, yY, hX_eq, hY_eq, hxX_eq, hxY_eq, hyX_ne, hyY_ne, hy_ne, h_vieta, h_roots⟩

/-- Unit 12: PutnamBench.putnam_1963_a6 (Putnam 1963 A6). Prove exactly this statement; do not change it. -/
theorem proof (F1 F2 U V A B C D P Q : EuclideanSpace ℝ (Fin 2))
(r : ℝ)
(E : Set (EuclideanSpace ℝ (Fin 2)))
(hE : E = {H : EuclideanSpace ℝ (Fin 2) | dist F1 H + dist F2 H = r})
(M : EuclideanSpace ℝ (Fin 2))
(hMuv : M = midpoint ℝ U V)
(hr : r > dist F1 F2)
(hUV : U ∈ E ∧ V ∈ E ∧ U ≠ V)
(hAB : A ∈ E ∧ B ∈ E ∧ A ≠ B)
(hCD : C ∈ E ∧ D ∈ E ∧ C ≠ D)
(hAC : A ≠ C)
(hBD : B ≠ D)
(hdistinct : segment ℝ A B ≠ segment ℝ U V ∧ segment ℝ C D ≠ segment ℝ U V ∧ segment ℝ A B ≠ segment ℝ C D)
(hM : M ∈ segment ℝ A B ∧ M ∈ segment ℝ C D)
(hP : Collinear ℝ {P, A, C} ∧ Collinear ℝ {P, U, V})
(hQ : Collinear ℝ {Q, B, D} ∧ Collinear ℝ {Q, U, V})
: M = midpoint ℝ P Q := by
  let e1 : EuclideanSpace ℝ (Fin 2) := U - M
  let e2 : EuclideanSpace ℝ (Fin 2) := !₂[-(e1 1), e1 0]
  have he1_ne : e1 ≠ 0 := by
    intro h
    have hU_eq_M : U = M := sub_eq_zero.mp h
    have hU_eq_V : U = V := by
      ext i
      have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) => v i) hU_eq_M
      rw [hMuv] at h1
      simp only [midpoint_eq_smul_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h1
      have h_inv2 : (⅟(2 : ℝ) : ℝ) = 1 / 2 := by norm_num
      rw [h_inv2] at h1
      linarith
    exact hUV.2.2 hU_eq_V
  have he1_norm_pos : 0 < ‖e1‖ := norm_pos_iff.mpr he1_ne
  have he_orth : inner ℝ e1 e2 = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, Fin.sum_univ_two, e2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have he_norm_sq : ‖e2‖ ^ 2 = ‖e1‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, e2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have h_coord : ∀ H : EuclideanSpace ℝ (Fin 2), ∃ x y : ℝ, H = M + x • e1 + y • e2 := by
    intro H
    let d := H - M
    let x := inner ℝ d e1 / ‖e1‖ ^ 2
    let y := inner ℝ d e2 / ‖e1‖ ^ 2
    refine ⟨x, y, ?_⟩
    have h_basis : d = x • e1 + y • e2 := by
      have h_norm_sq_pos : 0 < ‖e1‖ ^ 2 := sq_pos_of_pos he1_norm_pos
      have h_eq : ‖e1‖ ^ 2 • d = (inner ℝ d e1) • e1 + (inner ℝ d e2) • e2 := by
        ext i
        fin_cases i <;>
        · simp [e2, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
            EuclideanSpace.norm_sq_eq]
          ring
      have h_div := congr_arg (fun v => (‖e1‖ ^ 2)⁻¹ • v) h_eq
      simp only [smul_smul, inv_mul_cancel₀ h_norm_sq_pos.ne', one_smul, smul_add] at h_div
      simpa [x, y, div_eq_inv_mul] using h_div
    rw [add_assoc, ← h_basis]
    simp only [d]
    abel
  let Qfn : EuclideanSpace ℝ (Fin 2) → ℝ := fun H =>
    (r ^ 2 - dist F1 H ^ 2 + dist F2 H ^ 2) ^ 2 - 4 * r ^ 2 * dist F2 H ^ 2
  have hE_iff : ∀ H, H ∈ E ↔ Qfn H = 0 := by
    intro H
    rw [hE]
    exact ellipse_eq_quad F1 F2 H r hr
  have hQ_poly : ∃ a b c d e f : ℝ, ∀ x y : ℝ,
      Qfn (M + x • e1 + y • e2) = a * x ^ 2 + b * x * y + c * y ^ 2 + d * x + e * y + f :=
    quad_poly_coord F1 F2 M e1 e2 r he_orth he_norm_sq
  rcases hQ_poly with ⟨a, b, c, d, e, f, hQ_eq⟩
  have hU_xy : U = M + (1 : ℝ) • e1 + (0 : ℝ) • e2 := by simp [e1]
  have hV_xy : V = M + (-1 : ℝ) • e1 + (0 : ℝ) • e2 := by
    ext i
    simp only [e1, hMuv, midpoint_eq_smul_add, PiLp.add_apply, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul, zero_smul, add_zero]
    have h_inv2 : (⅟(2 : ℝ) : ℝ) = 1 / 2 := by norm_num
    rw [h_inv2]
    ring
  have hU0 : a + d + f = 0 := by
    have h := (hE_iff U).mp hUV.1
    rw [hU_xy, hQ_eq] at h
    linarith
  have hV0 : a - d + f = 0 := by
    have h := (hE_iff V).mp hUV.2.1
    rw [hV_xy, hQ_eq] at h
    linarith
  have hd0 : d = 0 := by linarith
  have hf_eq : f = -a := by linarith
  have ha_ne : a ≠ 0 := by
    intro ha0
    have h_all : ∀ x : ℝ, M + x • e1 ∈ E := by
      intro x
      rw [hE_iff, show M + x • e1 = M + x • e1 + (0 : ℝ) • e2 by simp, hQ_eq]
      rw [hd0, hf_eq, ha0]
      ring
    have hbig := h_all ((r + 1 + dist F1 M) / ‖e1‖)
    rw [hE] at hbig
    simp only [Set.mem_setOf_eq] at hbig
    have hdist_ge : r + 1 ≤ dist F1 (M + ((r + 1 + dist F1 M) / ‖e1‖) • e1) := by
      have h1 : ‖((r + 1 + dist F1 M) / ‖e1‖) • e1‖ = r + 1 + dist F1 M := by
        have hr0 : 0 < r := lt_of_le_of_lt dist_nonneg hr
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by positivity [dist_nonneg (x := F1) (y := M)]) he1_norm_pos.le)]
        field_simp [he1_norm_pos.ne']
      have h2 := dist_triangle (M + ((r + 1 + dist F1 M) / ‖e1‖) • e1) F1 M
      have h3 : dist (M + ((r + 1 + dist F1 M) / ‖e1‖) • e1) M =
          ‖((r + 1 + dist F1 M) / ‖e1‖) • e1‖ := by
        rw [dist_eq_norm, add_sub_cancel_left]
      linarith [dist_comm F1 (M + ((r + 1 + dist F1 M) / ‖e1‖) • e1)]
    have hd2_nonneg : 0 ≤ dist F2 (M + ((r + 1 + dist F1 M) / ‖e1‖) • e1) := dist_nonneg
    linarith
  have hM_not_E : M ∉ E := by
    intro hM_in
    have h := (hE_iff M).mp hM_in
    rw [show M = M + (0 : ℝ) • e1 + (0 : ℝ) • e2 by simp, hQ_eq, hf_eq] at h
    apply ha_ne
    linarith
  obtain ⟨α, xA, yA, xB, yB, hA_eq, hB_eq, hxA, hxB, hyA_ne, hyB_ne, hyAB_ne, h_vieta_AB, h_roots_AB⟩ :=
    on_line_of_quad M e1 e2 U V E Qfn he1_norm_pos he_orth he_norm_sq h_coord hE_iff
      a b c d e f hQ_eq hd0 hf_eq hU_xy hV_xy ha_ne hM_not_E
      A B hAB.1 hAB.2.1 hAB.2.2 hM.1 hdistinct.1
  obtain ⟨γ, xC, yC, xD, yD, hC_eq, hD_eq, hxC, hxD, hyC_ne, hyD_ne, hyCD_ne, h_vieta_CD, h_roots_CD⟩ :=
    on_line_of_quad M e1 e2 U V E Qfn he1_norm_pos he_orth he_norm_sq h_coord hE_iff
      a b c d e f hQ_eq hd0 hf_eq hU_xy hV_xy ha_ne hM_not_E
      C D hCD.1 hCD.2.1 hCD.2.2 hM.2 hdistinct.2.1
  have hαγ_ne : α ≠ γ := by
    intro hαγ
    subst hαγ
    have hC_root : yC = yA ∨ yC = yB := (h_roots_AB yC).mp ((h_roots_CD yC).mpr (Or.inl rfl))
    have hD_root : yD = yA ∨ yD = yB := (h_roots_AB yD).mp ((h_roots_CD yD).mpr (Or.inr rfl))
    rcases hC_root with rfl | rfl <;> rcases hD_root with hD1 | hD2
    · exact hyCD_ne hD1.symm
    · have hCA : C = A := by rw [hC_eq, hA_eq, hxC, hxA]
      have hDB : D = B := by rw [hD_eq, hB_eq, hxD, hxB, hD2]
      exact hdistinct.2.2 (by rw [hCA, hDB])
    · have hCB : C = B := by rw [hC_eq, hB_eq, hxC, hxB]
      have hDA : D = A := by rw [hD_eq, hA_eq, hxD, hxA, hD1]
      exact hdistinct.2.2 (by rw [hCB, hDA, segment_symm ℝ B A])
    · exact hyCD_ne hD2.symm
  have h_collinear_UV : ∀ R, Collinear ℝ {R, U, V} → ∃ r_coord : ℝ, R = M + r_coord • e1 := by
    intro R hR
    obtain ⟨t1, t2, ht12, rfl⟩ := aff_pair_of_collinear R U V hUV.2.2 hR
    refine ⟨t1 - t2, ?_⟩
    rw [hU_xy, hV_xy]
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hM_comb : t1 * M i + t2 * M i = M i := by
      calc t1 * M i + t2 * M i = (t1 + t2) * M i := by ring
        _ = 1 * M i := by rw [ht12]
        _ = M i := one_mul _
    linarith
  obtain ⟨p, hp_eq⟩ := h_collinear_UV P hP.2
  obtain ⟨q, hq_eq⟩ := h_collinear_UV Q hQ.2
  obtain ⟨hyAC_ne, hp_int⟩ := intercept_of_collinear M e1 e2 P A C
    he1_norm_pos he_orth he_norm_sq xA yA xC yC p hAC hyA_ne hA_eq hC_eq hp_eq hP.1
  obtain ⟨hyBD_ne, hq_int⟩ := intercept_of_collinear M e1 e2 Q B D
    he1_norm_pos he_orth he_norm_sq xB yB xD yD q hBD hyB_ne hB_eq hD_eq hq_eq hQ.1
  have hp_inv : p * (1 / yA - 1 / yC) = α - γ := by
    have h1 : xA * yC - xC * yA = (α - γ) * (yA * yC) := by rw [hxA, hxC]; ring
    have h2 : yC - yA = (1 / yA - 1 / yC) * (yA * yC) := by
      field_simp [hyA_ne, hyC_ne]
    rw [h1, h2] at hp_int
    exact mul_right_cancel₀ (mul_ne_zero hyA_ne hyC_ne) (by linarith)
  have hq_inv : q * (1 / yB - 1 / yD) = α - γ := by
    have h1 : xB * yD - xD * yB = (α - γ) * (yB * yD) := by rw [hxB, hxD]; ring
    have h2 : yD - yB = (1 / yB - 1 / yD) * (yB * yD) := by
      field_simp [hyB_ne, hyD_ne]
    rw [h1, h2] at hq_int
    exact mul_right_cancel₀ (mul_ne_zero hyB_ne hyD_ne) (by linarith)
  have h_neg : 1 / yB - 1 / yD = -(1 / yA - 1 / yC) := by linarith
  have h_pq_mul : (p + q) * (1 / yA - 1 / yC) = 0 := by
    rw [h_neg] at hq_inv
    linarith
  have h_diff_ne : 1 / yA - 1 / yC ≠ 0 := by
    intro h
    apply hyAC_ne
    have h1 : (yC - yA) / (yA * yC) = 0 := by
      have : (yC - yA) / (yA * yC) = 1 / yA - 1 / yC := by field_simp [hyA_ne, hyC_ne]
      rw [this, h]
    have h2 := (div_eq_zero_iff.mp h1).resolve_right (mul_ne_zero hyA_ne hyC_ne)
    linarith
  have hpq : p + q = 0 := (mul_eq_zero.mp h_pq_mul).resolve_right h_diff_ne
  rw [hp_eq, hq_eq, midpoint_eq_smul_add]
  ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have h_inv2 : (⅟(2 : ℝ) : ℝ) = 1 / 2 := by norm_num
  rw [h_inv2]
  calc M i = M i + (1 / 2 : ℝ) * (p + q) * e1 i := by rw [hpq]; ring
    _ = 1 / 2 * (M i + p * e1 i + (M i + q * e1 i)) := by ring

end Thsis.Unit12

