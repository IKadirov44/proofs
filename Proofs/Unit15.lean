import Statements.PutnamBench.Putnam1964A1

open PutnamBench

namespace Thsis.Unit15

private lemma dist_ge_sqrt_three_of_inner_le {a b c : EuclideanSpace ℝ (Fin 2)} {m : ℝ}
    (hm : 0 ≤ m) (hab : m ≤ dist a b) (hcb : m ≤ dist c b)
    (hinner : 2 * inner ℝ (a - b) (c - b) ≤ -(dist a b * dist c b)) :
    Real.sqrt 3 * m ≤ dist a c := by
  have hsq : 3 * m ^ 2 ≤ dist a c ^ 2 := by
    have h1 : dist a c ^ 2 = dist a b ^ 2 - 2 * inner ℝ (a - b) (c - b) + dist c b ^ 2 := by
      rw [dist_eq_norm, dist_eq_norm, dist_eq_norm]
      have hsub : a - c = (a - b) - (c - b) := by abel
      rw [hsub, norm_sub_sq_real]
    have h2 : m ^ 2 ≤ dist a b ^ 2 := by nlinarith
    have h3 : m ^ 2 ≤ dist c b ^ 2 := by nlinarith
    have h4 : m * m ≤ dist a b * dist c b := mul_le_mul hab hcb hm (by positivity)
    linarith
  have hsqrt : Real.sqrt (3 * m ^ 2) ≤ Real.sqrt (dist a c ^ 2) := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hm, Real.sqrt_sq dist_nonneg] at hsqrt
  exact hsqrt

private lemma dist_ge_sqrt_three_of_angle_ge {a b c : EuclideanSpace ℝ (Fin 2)} {m : ℝ}
    (hab_ne : a ≠ b) (hcb_ne : c ≠ b) (hm : 0 ≤ m) (hab : m ≤ dist a b) (hcb : m ≤ dist c b)
    (hang : 2 * Real.pi / 3 ≤ EuclideanGeometry.angle a b c) :
    Real.sqrt 3 * m ≤ dist a c := by
  refine dist_ge_sqrt_three_of_inner_le hm hab hcb ?_
  have hcos : Real.cos (EuclideanGeometry.angle a b c) ≤ -1 / 2 := by
    have hpi : EuclideanGeometry.angle a b c ≤ Real.pi := EuclideanGeometry.angle_le_pi a b c
    have hle := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) hpi hang
    have hcos_2pi3 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
      rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
      ring
    linarith
  have hinner : inner ℝ (a - b) (c - b) =
      Real.cos (EuclideanGeometry.angle a b c) * (dist a b * dist c b) := by
    rw [EuclideanGeometry.angle, InnerProductGeometry.cos_angle, dist_eq_norm, dist_eq_norm]
    simp only [vsub_eq_sub]
    have hna : ‖a - b‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hab_ne)
    have hnc : ‖c - b‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hcb_ne)
    field_simp [hna, hnc]
  rw [hinner]
  have hprod : 0 ≤ dist a b * dist c b := mul_nonneg dist_nonneg dist_nonneg
  nlinarith

private lemma orthonorm_2d (e₁ : EuclideanSpace ℝ (Fin 2)) (he₁ : ‖e₁‖ = 1) :
    let e₂ : EuclideanSpace ℝ (Fin 2) := !₂[-(e₁ 1), e₁ 0]
    ‖e₂‖ = 1 ∧ inner ℝ e₁ e₂ = 0 ∧
    ∀ x : EuclideanSpace ℝ (Fin 2),
      ‖x‖ ^ 2 = inner ℝ x e₁ ^ 2 + inner ℝ x e₂ ^ 2 ∧
      ∀ y : EuclideanSpace ℝ (Fin 2), inner ℝ x y = inner ℝ x e₁ * inner ℝ y e₁ + inner ℝ x e₂ * inner ℝ y e₂ := by
  intro e₂
  have he₁_sq : e₁ 0 ^ 2 + e₁ 1 ^ 2 = 1 := by
    have h := congr_arg (· ^ 2) he₁
    rw [EuclideanSpace.norm_sq_eq] at h
    simpa [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using h
  have he₂ : ‖e₂‖ = 1 := by
    rw [← Real.sqrt_sq (norm_nonneg e₂), EuclideanSpace.norm_sq_eq]
    simp [e₂, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    linarith
  have h_orth : inner ℝ e₁ e₂ = 0 := by
    rw [PiLp.inner_apply]
    simp [e₂, Fin.sum_univ_two]
    ring
  refine ⟨he₂, h_orth, fun x => ⟨?_, fun y => ?_⟩⟩
  · rw [EuclideanSpace.norm_sq_eq]
    simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial, e₂,
      Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    nlinarith [he₁_sq]
  · simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial, e₂,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    calc y 0 * x 0 + y 1 * x 1
        = (e₁ 0 ^ 2 + e₁ 1 ^ 2) * (y 0 * x 0 + y 1 * x 1) := by rw [he₁_sq, one_mul]
      _ = (e₁ 0 * x 0 + e₁ 1 * x 1) * (e₁ 0 * y 0 + e₁ 1 * y 1) +
          (-e₁ 1 * x 0 + e₁ 0 * x 1) * (-e₁ 1 * y 0 + e₁ 0 * y 1) := by ring

private lemma exists_obtuse_of_mem_convexHull (S : Finset (EuclideanSpace ℝ (Fin 2)))
    (P : EuclideanSpace ℝ (Fin 2)) (hPS : P ∉ S) (hmem : P ∈ convexHull ℝ (S : Set _)) :
    ∃ X ∈ S, ∃ Y ∈ S, X ≠ Y ∧ 2 * inner ℝ (X - P) (Y - P) ≤ -(dist X P * dist Y P) := by
  obtain ⟨ι, _, w, f, hw₀, hw₁, hf, hP⟩ := mem_convexHull_iff_exists_fintype.1 hmem
  let ι' := {i : ι // 0 < w i}
  have hι' : Nonempty ι' := by
    by_contra h
    rw [not_nonempty_iff] at h
    have hw_zero : ∀ i : ι, w i = 0 := fun i => le_antisymm (not_lt.mp fun hi => h.false ⟨i, hi⟩) (hw₀ i)
    simp [hw_zero] at hw₁
  let u : ι' → EuclideanSpace ℝ (Fin 2) := fun i => (‖f i.1 - P‖)⁻¹ • (f i.1 - P)
  let c : ι' → ℝ := fun i => w i.1 * ‖f i.1 - P‖
  have hf_ne : ∀ i : ι', f i.1 ≠ P := fun i h => hPS (h ▸ hf i.1)
  have hnorm_pos : ∀ i : ι', 0 < ‖f i.1 - P‖ := fun i => norm_pos_iff.mpr (sub_ne_zero.mpr (hf_ne i))
  have hc_pos : ∀ i : ι', 0 < c i := fun i => mul_pos i.2 (hnorm_pos i)
  have hu_norm : ∀ i : ι', ‖u i‖ = 1 := fun i => by
    simp only [u, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (hnorm_pos i).ne'
  have hsum_cu : ∑ i : ι', c i • u i = 0 := by
    have h1 : ∀ i : ι', c i • u i = w i.1 • (f i.1 - P) := fun i => by
      simp only [c, u, smul_smul]
      rw [mul_assoc, mul_inv_cancel₀ (hnorm_pos i).ne', mul_one]
    simp_rw [h1]
    have h2 : ∑ i : ι', w i.1 • (f i.1 - P) = ∑ i : ι, w i • (f i - P) := by
      rw [← Finset.sum_subtype (Finset.univ.filter (fun i => 0 < w i))
        (by intro x; simp) (fun i => w i • (f i - P))]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
      have : w i = 0 := le_antisymm hi (hw₀ i)
      simp [this]
    rw [h2]
    simp only [smul_sub, Finset.sum_sub_distrib, hP, ← Finset.sum_smul, hw₁, one_smul, sub_self]
  by_contra hno
  push_neg at hno
  have hu_gt : ∀ i j : ι', -(1 / 2 : ℝ) < inner ℝ (u i) (u j) := by
    intro i j
    by_cases hij : f i.1 = f j.1
    · have huij : u i = u j := by simp [u, hij]
      rw [huij, real_inner_self_eq_norm_sq, hu_norm]
      norm_num
    · have h := hno (f i.1) (hf i.1) (f j.1) (hf j.1) hij
      have hinner : inner ℝ (u i) (u j) =
          (‖f i.1 - P‖)⁻¹ * (‖f j.1 - P‖)⁻¹ * inner ℝ (f i.1 - P) (f j.1 - P) := by
        simp only [u, real_inner_smul_left, real_inner_smul_right]
        ring
      rw [hinner]
      rw [dist_eq_norm, dist_eq_norm] at h
      have hi := hnorm_pos i
      have hj := hnorm_pos j
      have hmul : -(‖f i.1 - P‖ * ‖f j.1 - P‖) < 2 * inner ℝ (f i.1 - P) (f j.1 - P) := h
      have hdiv : -(1 / 2 : ℝ) < ((‖f i.1 - P‖)⁻¹ * (‖f j.1 - P‖)⁻¹) * inner ℝ (f i.1 - P) (f j.1 - P) := by
        have hpos : 0 < ‖f i.1 - P‖ * ‖f j.1 - P‖ := mul_pos hi hj
        rw [show (‖f i.1 - P‖)⁻¹ * (‖f j.1 - P‖)⁻¹ * inner ℝ (f i.1 - P) (f j.1 - P) =
            inner ℝ (f i.1 - P) (f j.1 - P) / (‖f i.1 - P‖ * ‖f j.1 - P‖) by ring]
        rw [lt_div_iff₀ hpos]
        linarith
      exact hdiv
  obtain ⟨⟨i₀, j₀⟩, _, hmin⟩ := Finset.exists_min_image (Finset.univ : Finset (ι' × ι'))
    (fun p => inner ℝ (u p.1) (u p.2)) ⟨(Classical.arbitrary ι', Classical.arbitrary ι'), Finset.mem_univ _⟩
  set p := u i₀
  set q := u j₀
  set d := inner ℝ p q
  have hd_gt : -(1 / 2 : ℝ) < d := hu_gt i₀ j₀
  have hm_sq : ‖p + q‖ ^ 2 = 2 + 2 * d := by
    rw [norm_add_sq_real, hu_norm i₀, hu_norm j₀]
    ring
  have hm_pos : 0 < ‖p + q‖ := by
    refine norm_pos_iff.mpr fun h => ?_
    rw [h, norm_zero, zero_pow two_ne_zero] at hm_sq
    linarith
  let e₁ := (‖p + q‖)⁻¹ • (p + q)
  have he₁ : ‖e₁‖ = 1 := by
    simp only [e₁, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ hm_pos.ne'
  obtain ⟨he₂, h_orth, h_basis⟩ := orthonorm_2d e₁ he₁
  let e₂ : EuclideanSpace ℝ (Fin 2) := !₂[-(e₁ 1), e₁ 0]
  have hp_norm : ‖p‖ = 1 := hu_norm i₀
  have hq_norm : ‖q‖ = 1 := hu_norm j₀
  have hc₀_eq : inner ℝ p e₁ = (1 + d) / ‖p + q‖ := by
    simp only [e₁, real_inner_smul_right, inner_add_right, real_inner_self_eq_norm_sq]
    rw [hp_norm]
    change ‖p + q‖⁻¹ * (1 ^ 2 + d) = (1 + d) / ‖p + q‖
    ring
  have hq₁_eq : inner ℝ q e₁ = (1 + d) / ‖p + q‖ := by
    simp only [e₁, real_inner_smul_right, inner_add_right, real_inner_self_eq_norm_sq]
    rw [real_inner_comm, hq_norm]
    change ‖p + q‖⁻¹ * (d + 1 ^ 2) = (1 + d) / ‖p + q‖
    ring
  set c₀ := (1 + d) / ‖p + q‖
  have hc₀_sq : c₀ ^ 2 = (1 + d) / 2 := by
    dsimp [c₀]
    rw [div_pow, hm_sq]
    have : 2 + 2 * d ≠ 0 := by linarith
    field_simp [this]
  have hc₀_gt : (1 / 2 : ℝ) < c₀ := by
    have hc₀_pos : 0 ≤ c₀ := div_nonneg (by linarith) hm_pos.le
    nlinarith
  have hs_sum : inner ℝ p e₂ + inner ℝ q e₂ = 0 := by
    have : inner ℝ (p + q) e₂ = 0 := by
      have hpq : p + q = ‖p + q‖ • e₁ := by
        simp only [e₁, smul_smul, mul_inv_cancel₀ hm_pos.ne', one_smul]
      rw [hpq, real_inner_smul_left, h_orth, mul_zero]
    rw [← inner_add_left]
    exact this
  set s₁ := inner ℝ p e₂
  have hq₂_eq : inner ℝ q e₂ = -s₁ := by linarith
  have hp_sq : c₀ ^ 2 + s₁ ^ 2 = 1 := by
    have := (h_basis p).1
    rw [hu_norm i₀, hc₀_eq] at this
    linarith
  have hd_eq : d = 2 * c₀ ^ 2 - 1 := by linarith
  have hk_pos : ∀ k : ι', 0 < inner ℝ (u k) e₁ := by
    intro k
    by_contra hle
    push_neg at hle
    set x := inner ℝ (u k) e₁
    set y := inner ℝ (u k) e₂
    have hxy : x ^ 2 + y ^ 2 = 1 := by
      have := (h_basis (u k)).1
      rw [hu_norm k, one_pow] at this
      exact this.symm
    have hkp : inner ℝ (u k) p = x * c₀ + y * s₁ := by
      rw [(h_basis (u k)).2 p, hc₀_eq]
    have hkq : inner ℝ (u k) q = x * c₀ - y * s₁ := by
      rw [(h_basis (u k)).2 q, hq₁_eq, hq₂_eq]
      ring
    have hmin_p : d ≤ x * c₀ + y * s₁ := hkp ▸ hmin (k, i₀) (Finset.mem_univ _)
    have hmin_q : d ≤ x * c₀ - y * s₁ := hkq ▸ hmin (k, j₀) (Finset.mem_univ _)
    have habs_ys : |y * s₁| = |y| * |s₁| := abs_mul y s₁
    have hprod_le : 2 * c₀ ^ 2 - 1 ≤ x * c₀ - |y * s₁| := by
      rw [← hd_eq]
      rcases le_or_gt 0 (y * s₁) with h | h
      · rw [abs_of_nonneg h]; exact hmin_q
      · rw [abs_of_neg h]; linarith
    have hlhs : x * c₀ + (1 - 2 * c₀ ^ 2) ≥ |y * s₁| := by linarith
    have hc₀_le1 : c₀ ≤ 1 := by nlinarith
    by_cases hc2 : 1 - 2 * c₀ ^ 2 < 0
    · have : x * c₀ + (1 - 2 * c₀ ^ 2) < 0 := by nlinarith only [hle, hc₀_gt, hc2]
      linarith [abs_nonneg (y * s₁)]
    · push_neg at hc2
      have hx_lb : -(1 - 2 * c₀ ^ 2) ≤ x * c₀ := by linarith [abs_nonneg (y * s₁)]
      have h_id : c₀ ^ 2 * (c₀ ^ 2 * (3 - 4 * c₀ ^ 2) - x ^ 2 - 2 * c₀ * x * (1 - 2 * c₀ ^ 2)) =
          (2 * c₀ ^ 2 * (1 - c₀ ^ 2)) ^ 2 - (-c₀ * x - c₀ ^ 2 * (1 - 2 * c₀ ^ 2)) ^ 2 := by ring
      have h_abs : |-c₀ * x - c₀ ^ 2 * (1 - 2 * c₀ ^ 2)| < 2 * c₀ ^ 2 * (1 - c₀ ^ 2) := by
        rw [abs_lt]
        constructor
        · nlinarith only [hle, hc₀_gt, hc₀_le1, hc2]
        · have h1mc : 0 < 1 - c₀ ^ 2 := by nlinarith only [hc2]
          have h4c : 0 < 4 * c₀ ^ 2 - 1 := by nlinarith only [hc₀_gt]
          nlinarith only [hx_lb, h1mc, h4c]
      have h_pos_quad : 0 < c₀ ^ 2 * (3 - 4 * c₀ ^ 2) - x ^ 2 - 2 * c₀ * x * (1 - 2 * c₀ ^ 2) := by
        have hsq_pos : 0 < (2 * c₀ ^ 2 * (1 - c₀ ^ 2)) ^ 2 - (-c₀ * x - c₀ ^ 2 * (1 - 2 * c₀ ^ 2)) ^ 2 := by
          nlinarith only [h_abs, sq_abs (-c₀ * x - c₀ ^ 2 * (1 - 2 * c₀ ^ 2)),
            abs_nonneg (-c₀ * x - c₀ ^ 2 * (1 - 2 * c₀ ^ 2))]
        nlinarith only [h_id, hsq_pos, hc₀_gt]
      have hsq_le : (1 - c₀ ^ 2) * (1 - x ^ 2) ≤ (x * c₀ + (1 - 2 * c₀ ^ 2)) ^ 2 := by
        have h1 : y ^ 2 = 1 - x ^ 2 := by linarith
        have h2 : s₁ ^ 2 = 1 - c₀ ^ 2 := by linarith
        have h3 : (y * s₁) ^ 2 = (1 - c₀ ^ 2) * (1 - x ^ 2) := by
          calc (y * s₁) ^ 2 = y ^ 2 * s₁ ^ 2 := by ring
            _ = (1 - x ^ 2) * (1 - c₀ ^ 2) := by rw [h1, h2]
            _ = (1 - c₀ ^ 2) * (1 - x ^ 2) := by ring
        have h4 : |y * s₁| ^ 2 = (y * s₁) ^ 2 := sq_abs _
        nlinarith only [hlhs, h3, h4, abs_nonneg (y * s₁)]
      have hquad_simp : (1 - c₀ ^ 2) * (1 - x ^ 2) - (x * c₀ + (1 - 2 * c₀ ^ 2)) ^ 2 =
          c₀ ^ 2 * (3 - 4 * c₀ ^ 2) - x ^ 2 - 2 * c₀ * x * (1 - 2 * c₀ ^ 2) := by ring
      linarith
  have hsum_pos : 0 < inner ℝ (∑ k : ι', c k • u k) e₁ := by
    rw [sum_inner]
    refine Finset.sum_pos (fun k _ => ?_) Finset.univ_nonempty
    rw [real_inner_smul_left]
    exact mul_pos (hc_pos k) (hk_pos k)
  rw [hsum_cu, inner_zero_left] at hsum_pos
  exact lt_irrefl 0 hsum_pos

private lemma angle_eq_abs_arctan_sub (x y e₁ : EuclideanSpace ℝ (Fin 2)) (he₁ : ‖e₁‖ = 1)
    (hx : 0 < inner ℝ x e₁) (hy : 0 < inner ℝ y e₁) :
    let e₂ : EuclideanSpace ℝ (Fin 2) := !₂[-(e₁ 1), e₁ 0]
    InnerProductGeometry.angle x y =
      |Real.arctan (inner ℝ x e₂ / inner ℝ x e₁) - Real.arctan (inner ℝ y e₂ / inner ℝ y e₁)| := by
  intro e₂
  obtain ⟨_, _, h_basis⟩ := orthonorm_2d e₁ he₁
  set x₁ := inner ℝ x e₁
  set x₂ := inner ℝ x e₂
  set y₁ := inner ℝ y e₁
  set y₂ := inner ℝ y e₂
  set θx := Real.arctan (x₂ / x₁)
  set θy := Real.arctan (y₂ / y₁)
  have hnx : ‖x‖ = Real.sqrt (x₁ ^ 2 + x₂ ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg x), (h_basis x).1]
  have hny : ‖y‖ = Real.sqrt (y₁ ^ 2 + y₂ ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg y), (h_basis y).1]
  have hnx_pos : 0 < ‖x‖ := by
    rw [hnx]
    exact Real.sqrt_pos.mpr (by nlinarith)
  have hny_pos : 0 < ‖y‖ := by
    rw [hny]
    exact Real.sqrt_pos.mpr (by nlinarith)
  have hcos_x : Real.cos θx = x₁ / ‖x‖ := by
    rw [Real.cos_arctan, hnx]
    have h1 : 1 + (x₂ / x₁) ^ 2 = (x₁ ^ 2 + x₂ ^ 2) / x₁ ^ 2 := by field_simp [hx.ne']
    rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq hx.le]
    field_simp [hx.ne', (Real.sqrt_pos.mpr (by nlinarith : 0 < x₁ ^ 2 + x₂ ^ 2)).ne']
  have hsin_x : Real.sin θx = x₂ / ‖x‖ := by
    rw [Real.sin_arctan, hnx]
    have h1 : 1 + (x₂ / x₁) ^ 2 = (x₁ ^ 2 + x₂ ^ 2) / x₁ ^ 2 := by field_simp [hx.ne']
    rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq hx.le]
    field_simp [hx.ne', (Real.sqrt_pos.mpr (by nlinarith : 0 < x₁ ^ 2 + x₂ ^ 2)).ne']
  have hcos_y : Real.cos θy = y₁ / ‖y‖ := by
    rw [Real.cos_arctan, hny]
    have h1 : 1 + (y₂ / y₁) ^ 2 = (y₁ ^ 2 + y₂ ^ 2) / y₁ ^ 2 := by field_simp [hy.ne']
    rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq hy.le]
    field_simp [hy.ne', (Real.sqrt_pos.mpr (by nlinarith : 0 < y₁ ^ 2 + y₂ ^ 2)).ne']
  have hsin_y : Real.sin θy = y₂ / ‖y‖ := by
    rw [Real.sin_arctan, hny]
    have h1 : 1 + (y₂ / y₁) ^ 2 = (y₁ ^ 2 + y₂ ^ 2) / y₁ ^ 2 := by field_simp [hy.ne']
    rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq hy.le]
    field_simp [hy.ne', (Real.sqrt_pos.mpr (by nlinarith : 0 < y₁ ^ 2 + y₂ ^ 2)).ne']
  have hcos_sub : inner ℝ x y / (‖x‖ * ‖y‖) = Real.cos |θx - θy| := by
    rw [Real.cos_abs, Real.cos_sub, hcos_x, hcos_y, hsin_x, hsin_y, (h_basis x).2 y]
    ring
  rw [InnerProductGeometry.angle, hcos_sub]
  refine Real.arccos_cos (abs_nonneg _) ?_
  have hx_lt := Real.arctan_lt_pi_div_two (x₂ / x₁)
  have hx_gt := Real.neg_pi_div_two_lt_arctan (x₂ / x₁)
  have hy_lt := Real.arctan_lt_pi_div_two (y₂ / y₁)
  have hy_gt := Real.neg_pi_div_two_lt_arctan (y₂ / y₁)
  rw [abs_le]
  constructor <;> linarith

private lemma angle_add_of_pos_comb {a b c : EuclideanSpace ℝ (Fin 2)} {s : ℝ}
    (ha_ne : a ≠ 0) (hc_ne : c ≠ 0) (hs0 : 0 < s) (hs1 : s < 1) (hb_ne : b ≠ 0)
    (hb : b = (1 - s) • a + s • c) (h_not_opp : ∀ r : ℝ, 0 < r → c ≠ -r • a) :
    InnerProductGeometry.angle a c = InnerProductGeometry.angle a b + InnerProductGeometry.angle b c := by
  let u := (‖a‖)⁻¹ • a
  let w := (‖c‖)⁻¹ • c
  have hu_norm : ‖u‖ = 1 := by
    simp only [u, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr ha_ne)
  have hw_norm : ‖w‖ = 1 := by
    simp only [w, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hc_ne)
  have huw_ne : u + w ≠ 0 := by
    intro h
    have hw_eq : w = -u := eq_neg_of_add_eq_zero_right h
    have hc_eq : c = -(‖c‖ / ‖a‖) • a := by
      calc c = ‖c‖ • w := by simp [w, smul_smul, norm_ne_zero_iff.mpr hc_ne]
        _ = ‖c‖ • (-u) := by rw [hw_eq]
        _ = -(‖c‖ • (‖a‖⁻¹ • a)) := by rw [smul_neg]
        _ = -(‖c‖ / ‖a‖) • a := by rw [smul_smul, div_eq_mul_inv, neg_smul]
    exact h_not_opp (‖c‖ / ‖a‖) (div_pos (norm_pos_iff.mpr hc_ne) (norm_pos_iff.mpr ha_ne)) hc_eq
  have huw_pos : 0 < ‖u + w‖ := norm_pos_iff.mpr huw_ne
  let e₁ := (‖u + w‖)⁻¹ • (u + w)
  have he₁ : ‖e₁‖ = 1 := by
    simp only [e₁, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ huw_pos.ne'
  have h1_add : 0 < 1 + inner ℝ u w := by
    have hsq : ‖u + w‖ ^ 2 = 2 + 2 * inner ℝ u w := by
      rw [norm_add_sq_real, hu_norm, hw_norm]
      ring
    have : 0 < ‖u + w‖ ^ 2 := sq_pos_of_pos huw_pos
    linarith
  have hua_pos : 0 < inner ℝ a e₁ := by
    have ha_eq : a = ‖a‖ • u := by simp [u, smul_smul, norm_ne_zero_iff.mpr ha_ne]
    rw [ha_eq, real_inner_smul_left]
    refine mul_pos (norm_pos_iff.mpr ha_ne) ?_
    simp only [e₁, real_inner_smul_right, inner_add_right, real_inner_self_eq_norm_sq, hu_norm]
    exact mul_pos (inv_pos.mpr huw_pos) (by linarith)
  have huc_pos : 0 < inner ℝ c e₁ := by
    have hc_eq : c = ‖c‖ • w := by simp [w, smul_smul, norm_ne_zero_iff.mpr hc_ne]
    rw [hc_eq, real_inner_smul_left]
    refine mul_pos (norm_pos_iff.mpr hc_ne) ?_
    simp only [e₁, real_inner_smul_right, inner_add_right, real_inner_self_eq_norm_sq, hw_norm]
    rw [real_inner_comm]
    exact mul_pos (inv_pos.mpr huw_pos) (by linarith)
  have hub_pos : 0 < inner ℝ b e₁ := by
    rw [hb, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    exact add_pos (mul_pos (sub_pos.mpr hs1) hua_pos) (mul_pos hs0 huc_pos)
  rw [angle_eq_abs_arctan_sub a c e₁ he₁ hua_pos huc_pos,
      angle_eq_abs_arctan_sub a b e₁ he₁ hua_pos hub_pos,
      angle_eq_abs_arctan_sub b c e₁ he₁ hub_pos huc_pos]
  let e₂ : EuclideanSpace ℝ (Fin 2) := !₂[-(e₁ 1), e₁ 0]
  set a₁ := inner ℝ a e₁
  set a₂ := inner ℝ a e₂
  set b₁ := inner ℝ b e₁
  set b₂ := inner ℝ b e₂
  set c₁ := inner ℝ c e₁
  set c₂ := inner ℝ c e₂
  have hb₁_eq : b₁ = (1 - s) * a₁ + s * c₁ := by
    simp [b₁, hb, inner_add_left, real_inner_smul_left, a₁, c₁]
  have hb₂_eq : b₂ = (1 - s) * a₂ + s * c₂ := by
    simp [b₂, hb, inner_add_left, real_inner_smul_left, a₂, c₂]
  have hdiff1 : b₂ / b₁ - a₂ / a₁ = s * (a₁ * c₂ - a₂ * c₁) / (b₁ * a₁) := by
    field_simp [hua_pos.ne', hub_pos.ne']
    rw [hb₁_eq, hb₂_eq]
    ring
  have hdiff2 : c₂ / c₁ - b₂ / b₁ = (1 - s) * (a₁ * c₂ - a₂ * c₁) / (c₁ * b₁) := by
    field_simp [huc_pos.ne', hub_pos.ne']
    rw [hb₁_eq, hb₂_eq]
    ring
  rcases le_or_gt 0 (a₁ * c₂ - a₂ * c₁) with hD | hD
  · have h1 : a₂ / a₁ ≤ b₂ / b₁ := by
      rw [← sub_nonneg, hdiff1]
      exact div_nonneg (mul_nonneg hs0.le hD) (mul_nonneg hub_pos.le hua_pos.le)
    have h2 : b₂ / b₁ ≤ c₂ / c₁ := by
      rw [← sub_nonneg, hdiff2]
      exact div_nonneg (mul_nonneg (sub_pos.mpr hs1).le hD) (mul_nonneg huc_pos.le hub_pos.le)
    have ht1 : Real.arctan (a₂ / a₁) ≤ Real.arctan (b₂ / b₁) := Real.arctan_mono h1
    have ht2 : Real.arctan (b₂ / b₁) ≤ Real.arctan (c₂ / c₁) := Real.arctan_mono h2
    rw [abs_of_nonpos (sub_nonpos.mpr (ht1.trans ht2)),
        abs_of_nonpos (sub_nonpos.mpr ht1),
        abs_of_nonpos (sub_nonpos.mpr ht2)]
    ring
  · have h1 : b₂ / b₁ ≤ a₂ / a₁ := by
      rw [← sub_nonpos, hdiff1]
      exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hs0.le hD.le)
        (mul_nonneg hub_pos.le hua_pos.le)
    have h2 : c₂ / c₁ ≤ b₂ / b₁ := by
      rw [← sub_nonpos, hdiff2]
      exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr hs1).le hD.le)
        (mul_nonneg huc_pos.le hub_pos.le)
    have ht1 : Real.arctan (b₂ / b₁) ≤ Real.arctan (a₂ / a₁) := Real.arctan_mono h1
    have ht2 : Real.arctan (c₂ / c₁) ≤ Real.arctan (b₂ / b₁) := Real.arctan_mono h2
    rw [abs_of_nonneg (sub_nonneg.mpr (ht2.trans ht1)),
        abs_of_nonneg (sub_nonneg.mpr ht1),
        abs_of_nonneg (sub_nonneg.mpr ht2)]
    ring

/-- Unit 15: PutnamBench.putnam_1964_a1 (Putnam 1964 A1). Prove exactly this statement; do not change it. -/
theorem proof (A : Finset (EuclideanSpace ℝ (Fin 2)))
(hAcard : A.card = 6)
(dists : Set ℝ)
(hdists : dists = {d : ℝ | ∃ a b : EuclideanSpace ℝ (Fin 2), a ∈ A ∧ b ∈ A ∧ a ≠ b ∧ d = dist a b})
: (sSup dists / sInf dists ≥ Real.sqrt 3) := by
  have hdists_fin : dists.Finite := by
    rw [hdists]
    refine ((A.product A).finite_toSet.image (fun p => dist p.1 p.2)).subset ?_
    rintro d ⟨a, b, ha, hb, _, rfl⟩
    exact ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩
  have hdists_ne : dists.Nonempty := by
    have h1 : 1 < A.card := by omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h1
    rw [hdists]
    exact ⟨dist a b, a, b, ha, hb, hab, rfl⟩
  set m := sInf dists
  set M := sSup dists
  have hm_mem : m ∈ dists := hdists_fin.isClosed.csInf_mem hdists_ne hdists_fin.bddBelow
  have hm_pos : 0 < m := by
    rw [hdists] at hm_mem
    obtain ⟨a, b, _, _, hab, hm_eq⟩ := hm_mem
    rw [hm_eq]
    exact dist_pos.mpr hab
  have hm_le : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → m ≤ dist a b := by
    intro a ha b hb hab
    refine csInf_le hdists_fin.bddBelow ?_
    rw [hdists]
    exact ⟨a, b, ha, hb, hab, rfl⟩
  have hle_M : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → dist a b ≤ M := by
    intro a ha b hb hab
    refine le_csSup hdists_fin.bddAbove ?_
    rw [hdists]
    exact ⟨a, b, ha, hb, hab, rfl⟩
  suffices h_obt : ∃ X ∈ A, ∃ Y ∈ A, ∃ Z ∈ A,
      X ≠ Y ∧ Z ≠ Y ∧ 2 * inner ℝ (X - Y) (Z - Y) ≤ -(dist X Y * dist Z Y) by
    obtain ⟨X, hX, Y, hY, Z, hZ, hXY, hZY, hinner⟩ := h_obt
    have hXZ_ne : X ≠ Z := by
      intro hXZ
      subst hXZ
      have h1 : 2 * dist X Y ^ 2 ≤ -(dist X Y ^ 2) := by
        simpa [dist_eq_norm, real_inner_self_eq_norm_sq, sq] using hinner
      have h2 : 0 < dist X Y := dist_pos.mpr hXY
      nlinarith
    have h1 : Real.sqrt 3 * m ≤ dist X Z :=
      dist_ge_sqrt_three_of_inner_le hm_pos.le (hm_le X hX Y hY hXY) (hm_le Z hZ Y hY hZY) hinner
    have h2 : dist X Z ≤ M := hle_M X hX Z hZ hXZ_ne
    rw [ge_iff_le, le_div_iff₀ hm_pos]
    linarith
  by_cases h_conv : ∃ P ∈ A, P ∈ convexHull ℝ ((A.erase P) : Set _)
  · obtain ⟨P, hP, hmem⟩ := h_conv
    obtain ⟨X, hX, Z, hZ, hXZ, hinner⟩ :=
      exists_obtuse_of_mem_convexHull (A.erase P) P (Finset.notMem_erase P A) hmem
    exact ⟨X, Finset.mem_of_mem_erase hX, P, hP, Z, Finset.mem_of_mem_erase hZ,
      (Finset.ne_of_mem_erase hX), (Finset.ne_of_mem_erase hZ), hinner⟩
  push_neg at h_conv
  -- Case 2: All 6 points are extreme points of conv(A)
  have h_bad_fin : {t : ℝ | ∃ P ∈ A, ∃ Q ∈ A, P ≠ Q ∧ inner ℝ (P - Q) !₂[1, t] = 0}.Finite := by
    have hsub : {t : ℝ | ∃ P ∈ A, ∃ Q ∈ A, P ≠ Q ∧ inner ℝ (P - Q) !₂[1, t] = 0} ⊆
        (A.product A).biUnion (fun pq =>
          if pq.1 1 = pq.2 1 then ∅ else {-(pq.1 0 - pq.2 0) / (pq.1 1 - pq.2 1)}) := by
      intro t ⟨P, hP, Q, hQ, hPQ, hzero⟩
      rw [Finset.mem_coe, Finset.mem_biUnion]
      refine ⟨(P, Q), Finset.mem_product.mpr ⟨hP, hQ⟩, ?_⟩
      rw [PiLp.inner_apply, Fin.sum_univ_two] at hzero
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        RCLike.inner_apply, conj_trivial, PiLp.sub_apply] at hzero
      by_cases h1 : P 1 = Q 1
      · rw [h1, sub_self, mul_zero, add_zero, one_mul] at hzero
        have h0 : P 0 = Q 0 := sub_eq_zero.mp hzero
        exfalso
        apply hPQ
        ext i
        fin_cases i <;> assumption
      · simp only [h1, ↓reduceIte, Finset.mem_singleton]
        have hne : P 1 - Q 1 ≠ 0 := sub_ne_zero.mpr h1
        field_simp [hne]
        linarith
    exact Finset.finite_toSet _ |>.subset hsub
  obtain ⟨t, ht⟩ := (Set.infinite_univ.diff h_bad_fin).nonempty
  simp only [Set.mem_diff, Set.mem_univ, true_and, Set.mem_setOf_eq, not_exists, not_and] at ht
  let w : EuclideanSpace ℝ (Fin 2) := !₂[1, t]
  have hw_ne : w ≠ 0 := by
    intro h
    have : w 0 = 0 := by rw [h]; rfl
    simp [w] at this
  let v := (‖w‖)⁻¹ • w
  have hv_norm : ‖v‖ = 1 := by
    simp only [v, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw_ne)
  have hA_ne : A.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨P₀, hP₀, hP₀_min⟩ := A.exists_min_image (fun P => inner ℝ P v) hA_ne
  have hv_pos : ∀ P ∈ A.erase P₀, 0 < inner ℝ (P - P₀) v := by
    intro P hP
    have hPA := Finset.mem_of_mem_erase hP
    have hne := Finset.ne_of_mem_erase hP
    have hle := hP₀_min P hPA
    have hne_inner : inner ℝ (P - P₀) v ≠ 0 := by
      intro h0
      apply ht P hPA P₀ hP₀ hne
      simp only [v, real_inner_smul_right, mul_eq_zero, inv_eq_zero, norm_eq_zero, hw_ne,
        or_false] at h0
      simpa [w] using h0
    rw [inner_sub_left] at hne_inner ⊢
    exact lt_of_le_of_ne (sub_nonneg.mpr hle) hne_inner.symm
  let vperp : EuclideanSpace ℝ (Fin 2) := !₂[-(v 1), v 0]
  let slope : EuclideanSpace ℝ (Fin 2) → ℝ := fun P => inner ℝ (P - P₀) vperp / inner ℝ (P - P₀) v
  let L := (A.erase P₀).toList.mergeSort (fun x y => decide (slope x ≤ slope y))
  have hL_len : L.length = 5 := by
    rw [List.length_mergeSort, Finset.length_toList, Finset.card_erase_of_mem hP₀, hAcard]
  have hL_sorted : L.Pairwise (fun x y => slope x ≤ slope y) := by
    have hpw := List.pairwise_mergeSort (le := fun x y => decide (slope x ≤ slope y))
      (fun a b c h₁ h₂ => decide_eq_true ((of_decide_eq_true h₁).trans (of_decide_eq_true h₂)))
      (fun a b => by rcases le_total (slope a) (slope b) with h | h <;> simp [h])
      (A.erase P₀).toList
    exact hpw.imp (fun h => of_decide_eq_true h)
  have hL_nodup : L.Nodup :=
    (List.mergeSort_perm (A.erase P₀).toList _).nodup_iff.mpr (Finset.nodup_toList _)
  have hL_mem : ∀ x, x ∈ L ↔ x ∈ A.erase P₀ := fun x =>
    (List.mem_mergeSort).trans Finset.mem_toList
  let P : Fin 5 → EuclideanSpace ℝ (Fin 2) := fun i => L[i.1]'(by omega)
  have hP_mem : ∀ i : Fin 5, P i ∈ A.erase P₀ := fun i => (hL_mem (P i)).mp (List.getElem_mem _)
  have hP_inj : Function.Injective P := by
    intro i j hij
    have hval : i.1 = j.1 := (List.Nodup.getElem_inj_iff hL_nodup).mp hij
    exact Fin.ext hval
  have hP_slope_le : ∀ i j : Fin 5, i < j → slope (P i) ≤ slope (P j) := by
    intro i j hij
    exact List.pairwise_iff_getElem.mp hL_sorted i.1 j.1 (by omega) (by omega) hij
  have hP_slope_lt : ∀ i j : Fin 5, i < j → slope (P i) < slope (P j) := by
    intro i j hij
    refine lt_of_le_of_ne (hP_slope_le i j hij) ?_
    intro heq
    have hPi := hP_mem i
    have hPj := hP_mem j
    have hne_ij : P i ≠ P j := fun h => absurd (hP_inj h) (ne_of_lt hij)
    set xi := inner ℝ (P i - P₀) v
    set xj := inner ℝ (P j - P₀) v
    have hxi : 0 < xi := hv_pos (P i) hPi
    have hxj : 0 < xj := hv_pos (P j) hPj
    have h_perp : inner ℝ (P i - P₀) vperp * xj = inner ℝ (P j - P₀) vperp * xi := by
      have this := heq
      dsimp only [slope] at this
      change inner ℝ (P i - P₀) vperp / xi = inner ℝ (P j - P₀) vperp / xj at this
      field_simp [hxi.ne', hxj.ne'] at this
      linarith [this]
    obtain ⟨_, _, h_basis⟩ := orthonorm_2d v hv_norm
    have h_vec : xj • (P i - P₀) = xi • (P j - P₀) := by
      have h1 : inner ℝ (xj • (P i - P₀)) v = inner ℝ (xi • (P j - P₀)) v := by
        simp [real_inner_smul_left]; ring
      have h2 : inner ℝ (xj • (P i - P₀)) vperp = inner ℝ (xi • (P j - P₀)) vperp := by
        simp [real_inner_smul_left]; linarith [h_perp]
      rw [← sub_eq_zero]
      have hsq := (h_basis (xj • (P i - P₀) - xi • (P j - P₀))).1
      rw [inner_sub_left, inner_sub_left, h1, h2, sub_self, sub_self] at hsq
      norm_num at hsq
      exact hsq
    rcases le_or_gt xi xj with hle | hlt
    · have hPi_mem : P i ∈ convexHull ℝ ((A.erase (P i)) : Set _) := by
        have hcomb : P i = (1 - xi / xj) • P₀ + (xi / xj) • P j := by
          have h1 : P i - P₀ = (xi / xj) • (P j - P₀) := by
            rw [← smul_right_inj hxj.ne', smul_smul, mul_div_cancel₀ _ hxj.ne']
            exact h_vec
          calc P i = P₀ + (P i - P₀) := by abel
            _ = P₀ + (xi / xj) • (P j - P₀) := by rw [h1]
            _ = (1 - xi / xj) • P₀ + (xi / xj) • P j := by module
        have hP₀_er : P₀ ∈ A.erase (P i) := Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase hPi).symm, hP₀⟩
        have hPj_er : P j ∈ A.erase (P i) := Finset.mem_erase.mpr ⟨hne_ij.symm, Finset.mem_of_mem_erase hPj⟩
        rw [mem_convexHull_iff_exists_fintype]
        refine ⟨Fin 2, inferInstance, ![1 - xi / xj, xi / xj], ![P₀, P j], ?_, ?_, ?_, ?_⟩
        · intro k; fin_cases k <;> dsimp
          · rw [sub_nonneg, div_le_one hxj]; exact hle
          · exact div_nonneg hxi.le hxj.le
        · simp [Fin.sum_univ_two]
        · intro k; fin_cases k
          · exact hP₀_er
          · exact hPj_er
        · simp [Fin.sum_univ_two]; exact hcomb.symm
      exact h_conv (P i) (Finset.mem_of_mem_erase hPi) hPi_mem
    · have hPj_mem : P j ∈ convexHull ℝ ((A.erase (P j)) : Set _) := by
        have hcomb : P j = (1 - xj / xi) • P₀ + (xj / xi) • P i := by
          have h1 : P j - P₀ = (xj / xi) • (P i - P₀) := by
            rw [← smul_right_inj hxi.ne', smul_smul, mul_div_cancel₀ _ hxi.ne']
            exact h_vec.symm
          calc P j = P₀ + (P j - P₀) := by abel
            _ = P₀ + (xj / xi) • (P i - P₀) := by rw [h1]
            _ = (1 - xj / xi) • P₀ + (xj / xi) • P i := by module
        have hP₀_er : P₀ ∈ A.erase (P j) := Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase hPj).symm, hP₀⟩
        have hPi_er : P i ∈ A.erase (P j) := Finset.mem_erase.mpr ⟨hne_ij, Finset.mem_of_mem_erase hPi⟩
        rw [mem_convexHull_iff_exists_fintype]
        refine ⟨Fin 2, inferInstance, ![1 - xj / xi, xj / xi], ![P₀, P i], ?_, ?_, ?_, ?_⟩
        · intro k; fin_cases k <;> dsimp
          · rw [sub_nonneg, div_le_one hxi]; exact hlt.le
          · exact div_nonneg hxj.le hxi.le
        · simp [Fin.sum_univ_two]
        · intro k; fin_cases k
          · exact hP₀_er
          · exact hPi_er
        · simp [Fin.sum_univ_two]; exact hcomb.symm
      exact h_conv (P j) (Finset.mem_of_mem_erase hPj) hPj_mem
  -- Sum of angles at P₀:
  have hP0_sum : EuclideanGeometry.angle (P 0) P₀ (P 4) =
      ∑ k : Fin 4, EuclideanGeometry.angle (P k.castSucc) P₀ (P k.succ) := by
    have h_ang : ∀ i j : Fin 5, EuclideanGeometry.angle (P i) P₀ (P j) =
        |Real.arctan (slope (P i)) - Real.arctan (slope (P j))| := fun i j =>
      angle_eq_abs_arctan_sub (P i - P₀) (P j - P₀) v hv_norm
        (hv_pos (P i) (hP_mem i)) (hv_pos (P j) (hP_mem j))
    simp_rw [h_ang]
    have h_mono : ∀ i j : Fin 5, i ≤ j → Real.arctan (slope (P i)) ≤ Real.arctan (slope (P j)) := by
      intro i j hij
      rcases eq_or_lt_of_le hij with rfl | hlt
      · rfl
      · exact (Real.arctan_mono (hP_slope_lt i j hlt).le)
    rw [abs_of_nonpos (sub_nonpos.mpr (h_mono 0 4 (by decide)))]
    have hk_le : ∀ k : Fin 4,
        |Real.arctan (slope (P k.castSucc)) - Real.arctan (slope (P k.succ))| =
        Real.arctan (slope (P k.succ)) - Real.arctan (slope (P k.castSucc)) := by
      intro k
      rw [abs_of_nonpos (sub_nonpos.mpr (h_mono k.castSucc k.succ (Fin.castSucc_le_succ k)))]
      ring
    simp_rw [hk_le]
    rw [Fin.sum_univ_four]
    change -(Real.arctan (slope (P 0)) - Real.arctan (slope (P 4))) =
      (Real.arctan (slope (P 1)) - Real.arctan (slope (P 0))) +
      (Real.arctan (slope (P 2)) - Real.arctan (slope (P 1))) +
      (Real.arctan (slope (P 3)) - Real.arctan (slope (P 2))) +
      (Real.arctan (slope (P 4)) - Real.arctan (slope (P 3)))
    ring
  -- Interior angles at P 1, P 2, P 3:
  have hPk_sum : ∀ k : Fin 3,
      EuclideanGeometry.angle (P k.castSucc.castSucc) (P k.succ.castSucc) (P k.succ.succ) =
      EuclideanGeometry.angle (P k.castSucc.castSucc) (P k.succ.castSucc) P₀ +
      EuclideanGeometry.angle P₀ (P k.succ.castSucc) (P k.succ.succ) := by
    intro k
    set A₁ := P k.castSucc.castSucc
    set A₂ := P k.succ.castSucc
    set A₃ := P k.succ.succ
    have hA₁ := hP_mem k.castSucc.castSucc
    have hA₂ := hP_mem k.succ.castSucc
    have hA₃ := hP_mem k.succ.succ
    have hs12 : slope A₁ < slope A₂ := hP_slope_lt _ _ (by fin_cases k <;> decide)
    have hs23 : slope A₂ < slope A₃ := hP_slope_lt _ _ (by fin_cases k <;> decide)
    set x₁ := inner ℝ (A₁ - P₀) v
    set y₁ := inner ℝ (A₁ - P₀) vperp
    set x₂ := inner ℝ (A₂ - P₀) v
    set y₂ := inner ℝ (A₂ - P₀) vperp
    set x₃ := inner ℝ (A₃ - P₀) v
    set y₃ := inner ℝ (A₃ - P₀) vperp
    have hx₁ : 0 < x₁ := hv_pos A₁ hA₁
    have hx₂ : 0 < x₂ := hv_pos A₂ hA₂
    have hx₃ : 0 < x₃ := hv_pos A₃ hA₃
    have hd1 : 0 < x₁ * y₂ - y₁ * x₂ := by
      have : y₁ / x₁ < y₂ / x₂ := hs12
      rw [div_lt_div_iff₀ hx₁ hx₂] at this
      linarith
    have hd2 : 0 < x₂ * y₃ - y₂ * x₃ := by
      have : y₂ / x₂ < y₃ / x₃ := hs23
      rw [div_lt_div_iff₀ hx₂ hx₃] at this
      linarith
    set s := (x₁ * y₂ - y₁ * x₂) / ((x₁ * y₂ - y₁ * x₂) + (x₂ * y₃ - y₂ * x₃))
    have hs0 : 0 < s := div_pos hd1 (by linarith)
    have hs1 : s < 1 := by
      rw [div_lt_one (by linarith)]
      linarith
    set Q := (1 - s) • A₁ + s • A₃
    have hQ_ray : ∃ c : ℝ, 0 < c ∧ Q - P₀ = c • (A₂ - P₀) := by
      set c := ((1 - s) * x₁ + s * x₃) / x₂
      refine ⟨c, div_pos (add_pos (mul_pos (sub_pos.mpr hs1) hx₁) (mul_pos hs0 hx₃)) hx₂, ?_⟩
      obtain ⟨_, _, h_basis⟩ := orthonorm_2d v hv_norm
      have h1 : inner ℝ (Q - P₀) v = inner ℝ (c • (A₂ - P₀)) v := by
        have hQ_sub : Q - P₀ = (1 - s) • (A₁ - P₀) + s • (A₃ - P₀) := by
          dsimp [Q]; module
        rw [hQ_sub, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left]
        dsimp [c, x₁, x₂, x₃]
        have hx₂_ne : inner ℝ (A₂ - P₀) v ≠ 0 := hx₂.ne'
        field_simp [hx₂_ne]
      have h2 : inner ℝ (Q - P₀) vperp = inner ℝ (c • (A₂ - P₀)) vperp := by
        have hQ_sub : Q - P₀ = (1 - s) • (A₁ - P₀) + s • (A₃ - P₀) := by
          dsimp [Q]; module
        rw [hQ_sub, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left]
        dsimp [c, s]
        field_simp [hx₂.ne', (by linarith : (x₁ * y₂ - y₁ * x₂) + (x₂ * y₃ - y₂ * x₃) ≠ 0)]
        ring
      rw [← sub_eq_zero]
      have hsq := (h_basis (Q - P₀ - c • (A₂ - P₀))).1
      rw [inner_sub_left (Q - P₀), inner_sub_left (Q - P₀), h1, h2, sub_self, sub_self] at hsq
      norm_num at hsq
      exact hsq
    obtain ⟨c, hc_pos, hc_eq⟩ := hQ_ray
    have hc_lt1 : c < 1 := by
      by_contra hc_ge
      push_neg at hc_ge
      have hA₂_mem : A₂ ∈ convexHull ℝ ((A.erase A₂) : Set _) := by
        have hcomb : A₂ = (1 - c⁻¹) • P₀ + ((1 - s) * c⁻¹) • A₁ + (s * c⁻¹) • A₃ := by
          have h1 : A₂ - P₀ = c⁻¹ • (Q - P₀) := by
            rw [hc_eq, smul_smul, inv_mul_cancel₀ hc_pos.ne', one_smul]
          have h2 : Q - P₀ = (1 - s) • (A₁ - P₀) + s • (A₃ - P₀) := by dsimp [Q]; module
          rw [h2, smul_add, smul_smul, smul_smul] at h1
          have h3 : A₂ = P₀ + ((1 - s) * c⁻¹) • (A₁ - P₀) + (s * c⁻¹) • (A₃ - P₀) := by
            calc A₂ = P₀ + (A₂ - P₀) := by abel
              _ = P₀ + ((c⁻¹ * (1 - s)) • (A₁ - P₀) + (c⁻¹ * s) • (A₃ - P₀)) := by rw [h1]
              _ = P₀ + ((1 - s) * c⁻¹) • (A₁ - P₀) + (s * c⁻¹) • (A₃ - P₀) := by module
          rw [h3]; module
        have hw0 : 0 ≤ 1 - c⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hc_ge)
        have hw1 : 0 ≤ (1 - s) * c⁻¹ := mul_nonneg (sub_pos.mpr hs1).le (inv_pos.mpr hc_pos).le
        have hw2 : 0 ≤ s * c⁻¹ := mul_nonneg hs0.le (inv_pos.mpr hc_pos).le
        have hsum : (1 - c⁻¹) + (1 - s) * c⁻¹ + s * c⁻¹ = 1 := by
          field_simp [hc_pos.ne']; ring
        have hP₀_er : P₀ ∈ A.erase A₂ := Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase hA₂).symm, hP₀⟩
        have hA₁_er : A₁ ∈ A.erase A₂ := Finset.mem_erase.mpr
          ⟨fun h => absurd (hP_inj h) (by fin_cases k <;> decide), Finset.mem_of_mem_erase hA₁⟩
        have hA₃_er : A₃ ∈ A.erase A₂ := Finset.mem_erase.mpr
          ⟨fun h => absurd (hP_inj h) (by fin_cases k <;> decide), Finset.mem_of_mem_erase hA₃⟩
        let w' : Fin 3 → ℝ := ![1 - c⁻¹, (1 - s) * c⁻¹, s * c⁻¹]
        let z' : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![P₀, A₁, A₃]
        have hmem_f : A₂ ∈ convexHull ℝ ((A.erase A₂) : Set _) := by
          rw [mem_convexHull_iff_exists_fintype]
          refine ⟨Fin 3, inferInstance, w', z', ?_, ?_, ?_, ?_⟩
          · intro i; fin_cases i <;> assumption
          · simp [w', Fin.sum_univ_three]; exact hsum
          · intro i; fin_cases i
            · exact hP₀_er
            · exact hA₁_er
            · exact hA₃_er
          · simp [w', z', Fin.sum_univ_three]; exact hcomb.symm
        exact hmem_f
      exact h_conv A₂ (Finset.mem_of_mem_erase hA₂) hA₂_mem
    have hQ_sub : Q - A₂ = (1 - c) • (P₀ - A₂) := by
      have : Q - P₀ = c • (A₂ - P₀) := hc_eq
      have : Q - A₂ = (1 - c) • (P₀ - A₂) := by
        calc Q - A₂ = (Q - P₀) - (A₂ - P₀) := by abel
          _ = c • (A₂ - P₀) - (A₂ - P₀) := by rw [hc_eq]
          _ = (1 - c) • (P₀ - A₂) := by module
      exact this
    have hQ_comb : Q - A₂ = (1 - s) • (A₁ - A₂) + s • (A₃ - A₂) := by
      dsimp [Q]; module
    have hA₁₂ : A₁ - A₂ ≠ 0 := sub_ne_zero.mpr (fun h => absurd (hP_inj h) (by fin_cases k <;> decide))
    have hA₃₂ : A₃ - A₂ ≠ 0 := sub_ne_zero.mpr (fun h => absurd (hP_inj h) (by fin_cases k <;> decide))
    have hP₀₂ : P₀ - A₂ ≠ 0 := sub_ne_zero.mpr (Finset.ne_of_mem_erase hA₂).symm
    have hQ₂ : Q - A₂ ≠ 0 := by
      rw [hQ_sub]
      exact smul_ne_zero (sub_pos.mpr hc_lt1).ne' hP₀₂
    have h_not_opp : ∀ r : ℝ, 0 < r → A₃ - A₂ ≠ -r • (A₁ - A₂) := by
      intro r hr heq
      have hA₂_mem : A₂ ∈ convexHull ℝ ((A.erase A₂) : Set _) := by
        have hcomb : A₂ = (r / (1 + r)) • A₁ + (1 / (1 + r)) • A₃ := by
          have : (1 + r) • A₂ = r • A₁ + A₃ := by
            have h1 : A₃ - A₂ + r • (A₁ - A₂) = 0 := by rw [heq]; module
            symm
            rw [← sub_eq_zero]
            calc r • A₁ + A₃ - (1 + r) • A₂ = A₃ - A₂ + r • (A₁ - A₂) := by module
              _ = 0 := h1
          rw [← smul_right_inj (by linarith : 1 + r ≠ 0), smul_add, smul_smul, smul_smul]
          field_simp [(by linarith : 1 + r ≠ 0)]
          rw [this]; module
        have hA₁_er : A₁ ∈ A.erase A₂ := Finset.mem_erase.mpr
          ⟨fun h => absurd (hP_inj h) (by fin_cases k <;> decide), Finset.mem_of_mem_erase hA₁⟩
        have hA₃_er : A₃ ∈ A.erase A₂ := Finset.mem_erase.mpr
          ⟨fun h => absurd (hP_inj h) (by fin_cases k <;> decide), Finset.mem_of_mem_erase hA₃⟩
        rw [mem_convexHull_iff_exists_fintype]
        refine ⟨Fin 2, inferInstance, ![r / (1 + r), 1 / (1 + r)], ![A₁, A₃], ?_, ?_, ?_, ?_⟩
        · intro i; fin_cases i
          · exact div_nonneg hr.le (by linarith)
          · exact div_nonneg zero_le_one (by linarith)
        · simp [Fin.sum_univ_two]; field_simp [(by linarith : 1 + r ≠ 0)]; ring
        · intro i; fin_cases i
          · exact hA₁_er
          · exact hA₃_er
        · simpa [Fin.sum_univ_two] using hcomb.symm
      exact h_conv A₂ (Finset.mem_of_mem_erase hA₂) hA₂_mem
    have h_ang_add := angle_add_of_pos_comb hA₁₂ hA₃₂ hs0 hs1 hQ₂ hQ_comb h_not_opp
    have h_ang1 : InnerProductGeometry.angle (A₁ - A₂) (Q - A₂) =
        InnerProductGeometry.angle (A₁ - A₂) (P₀ - A₂) := by
      rw [hQ_sub, InnerProductGeometry.angle_smul_right_of_pos _ _ (sub_pos.mpr hc_lt1)]
    have h_ang2 : InnerProductGeometry.angle (Q - A₂) (A₃ - A₂) =
        InnerProductGeometry.angle (P₀ - A₂) (A₃ - A₂) := by
      rw [hQ_sub, InnerProductGeometry.angle_smul_left_of_pos _ _ (sub_pos.mpr hc_lt1)]
    rw [EuclideanGeometry.angle, EuclideanGeometry.angle, EuclideanGeometry.angle]
    simp only [vsub_eq_sub]
    rw [← h_ang1, ← h_ang2]
    exact h_ang_add
  -- Now sum the 4 triangles!
  have h0 := EuclideanGeometry.angle_add_angle_add_angle_eq_pi (P 0) (Finset.ne_of_mem_erase (hP_mem 1))
  have h1 := EuclideanGeometry.angle_add_angle_add_angle_eq_pi (P 1) (Finset.ne_of_mem_erase (hP_mem 2))
  have h2 := EuclideanGeometry.angle_add_angle_add_angle_eq_pi (P 2) (Finset.ne_of_mem_erase (hP_mem 3))
  have h3 := EuclideanGeometry.angle_add_angle_add_angle_eq_pi (P 3) (Finset.ne_of_mem_erase (hP_mem 4))
  have hsum_6 :
      EuclideanGeometry.angle (P 0) P₀ (P 4) +
      EuclideanGeometry.angle P₀ (P 0) (P 1) +
      EuclideanGeometry.angle (P 0) (P 1) (P 2) +
      EuclideanGeometry.angle (P 1) (P 2) (P 3) +
      EuclideanGeometry.angle (P 2) (P 3) (P 4) +
      EuclideanGeometry.angle (P 3) (P 4) P₀ = 4 * Real.pi := by
    have hk0 := hPk_sum 0
    have hk1 := hPk_sum 1
    have hk2 := hPk_sum 2
    rw [Fin.sum_univ_four] at hP0_sum
    have hc0 : EuclideanGeometry.angle (P 1) (P 0) P₀ = EuclideanGeometry.angle P₀ (P 0) (P 1) :=
      EuclideanGeometry.angle_comm _ _ _
    have hc1 : EuclideanGeometry.angle P₀ (P 1) (P 0) = EuclideanGeometry.angle (P 0) (P 1) P₀ :=
      EuclideanGeometry.angle_comm _ _ _
    have hc1' : EuclideanGeometry.angle (P 2) (P 1) P₀ = EuclideanGeometry.angle P₀ (P 1) (P 2) :=
      EuclideanGeometry.angle_comm _ _ _
    have hc2 : EuclideanGeometry.angle P₀ (P 2) (P 1) = EuclideanGeometry.angle (P 1) (P 2) P₀ :=
      EuclideanGeometry.angle_comm _ _ _
    have hc2' : EuclideanGeometry.angle (P 3) (P 2) P₀ = EuclideanGeometry.angle P₀ (P 2) (P 3) :=
      EuclideanGeometry.angle_comm _ _ _
    have hc3 : EuclideanGeometry.angle P₀ (P 3) (P 2) = EuclideanGeometry.angle (P 2) (P 3) P₀ :=
      EuclideanGeometry.angle_comm _ _ _
    have hc3' : EuclideanGeometry.angle (P 4) (P 3) P₀ = EuclideanGeometry.angle P₀ (P 3) (P 4) :=
      EuclideanGeometry.angle_comm _ _ _
    have hc4 : EuclideanGeometry.angle P₀ (P 4) (P 3) = EuclideanGeometry.angle (P 3) (P 4) P₀ :=
      EuclideanGeometry.angle_comm _ _ _
    change EuclideanGeometry.angle (P 0) (P 1) (P 2) =
      EuclideanGeometry.angle (P 0) (P 1) P₀ + EuclideanGeometry.angle P₀ (P 1) (P 2) at hk0
    change EuclideanGeometry.angle (P 1) (P 2) (P 3) =
      EuclideanGeometry.angle (P 1) (P 2) P₀ + EuclideanGeometry.angle P₀ (P 2) (P 3) at hk1
    change EuclideanGeometry.angle (P 2) (P 3) (P 4) =
      EuclideanGeometry.angle (P 2) (P 3) P₀ + EuclideanGeometry.angle P₀ (P 3) (P 4) at hk2
    change EuclideanGeometry.angle (P 0) P₀ (P 4) =
      EuclideanGeometry.angle (P 0) P₀ (P 1) + EuclideanGeometry.angle (P 1) P₀ (P 2) +
      EuclideanGeometry.angle (P 2) P₀ (P 3) + EuclideanGeometry.angle (P 3) P₀ (P 4) at hP0_sum
    linarith
  -- At least one of the 6 angles is ≥ 2 * π / 3
  have h_one_ge :
      2 * Real.pi / 3 ≤ EuclideanGeometry.angle (P 0) P₀ (P 4) ∨
      2 * Real.pi / 3 ≤ EuclideanGeometry.angle P₀ (P 0) (P 1) ∨
      2 * Real.pi / 3 ≤ EuclideanGeometry.angle (P 0) (P 1) (P 2) ∨
      2 * Real.pi / 3 ≤ EuclideanGeometry.angle (P 1) (P 2) (P 3) ∨
      2 * Real.pi / 3 ≤ EuclideanGeometry.angle (P 2) (P 3) (P 4) ∨
      2 * Real.pi / 3 ≤ EuclideanGeometry.angle (P 3) (P 4) P₀ := by
    by_contra hlt
    push_neg at hlt
    linarith
  have h_from_ang : ∀ {X Y Z : EuclideanSpace ℝ (Fin 2)},
      X ∈ A → Y ∈ A → Z ∈ A → X ≠ Y → Z ≠ Y →
      2 * Real.pi / 3 ≤ EuclideanGeometry.angle X Y Z →
      ∃ X' ∈ A, ∃ Y' ∈ A, ∃ Z' ∈ A,
        X' ≠ Y' ∧ Z' ≠ Y' ∧ 2 * inner ℝ (X' - Y') (Z' - Y') ≤ -(dist X' Y' * dist Z' Y') := by
    intro X Y Z hX hY hZ hXY hZY hang
    refine ⟨X, hX, Y, hY, Z, hZ, hXY, hZY, ?_⟩
    have hcos : Real.cos (EuclideanGeometry.angle X Y Z) ≤ -1 / 2 := by
      have hpi : EuclideanGeometry.angle X Y Z ≤ Real.pi := EuclideanGeometry.angle_le_pi X Y Z
      have hle := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) hpi hang
      have hcos_2pi3 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
        rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
          Real.cos_pi_div_three]
        ring
      linarith
    have hinner : inner ℝ (X - Y) (Z - Y) =
        Real.cos (EuclideanGeometry.angle X Y Z) * (dist X Y * dist Z Y) := by
      rw [EuclideanGeometry.angle, InnerProductGeometry.cos_angle, dist_eq_norm, dist_eq_norm]
      simp only [vsub_eq_sub]
      have hnx : ‖X - Y‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hXY)
      have hnz : ‖Z - Y‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hZY)
      field_simp [hnx, hnz]
    rw [hinner]
    have hprod : 0 ≤ dist X Y * dist Z Y := mul_nonneg dist_nonneg dist_nonneg
    nlinarith
  rcases h_one_ge with h | h | h | h | h | h
  · exact h_from_ang (Finset.mem_of_mem_erase (hP_mem 0)) hP₀ (Finset.mem_of_mem_erase (hP_mem 4))
      (Finset.ne_of_mem_erase (hP_mem 0)) (Finset.ne_of_mem_erase (hP_mem 4)) h
  · exact h_from_ang hP₀ (Finset.mem_of_mem_erase (hP_mem 0)) (Finset.mem_of_mem_erase (hP_mem 1))
      (Finset.ne_of_mem_erase (hP_mem 0)).symm (fun heq => absurd (hP_inj heq) (by decide)) h
  · exact h_from_ang (Finset.mem_of_mem_erase (hP_mem 0)) (Finset.mem_of_mem_erase (hP_mem 1))
      (Finset.mem_of_mem_erase (hP_mem 2)) (fun heq => absurd (hP_inj heq) (by decide))
      (fun heq => absurd (hP_inj heq) (by decide)) h
  · exact h_from_ang (Finset.mem_of_mem_erase (hP_mem 1)) (Finset.mem_of_mem_erase (hP_mem 2))
      (Finset.mem_of_mem_erase (hP_mem 3)) (fun heq => absurd (hP_inj heq) (by decide))
      (fun heq => absurd (hP_inj heq) (by decide)) h
  · exact h_from_ang (Finset.mem_of_mem_erase (hP_mem 2)) (Finset.mem_of_mem_erase (hP_mem 3))
      (Finset.mem_of_mem_erase (hP_mem 4)) (fun heq => absurd (hP_inj heq) (by decide))
      (fun heq => absurd (hP_inj heq) (by decide)) h
  · exact h_from_ang (Finset.mem_of_mem_erase (hP_mem 3)) (Finset.mem_of_mem_erase (hP_mem 4)) hP₀
      (fun heq => absurd (hP_inj heq) (by decide)) (Finset.ne_of_mem_erase (hP_mem 4)).symm h

end Thsis.Unit15

