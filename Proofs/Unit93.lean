import Statements.PutnamBench.Putnam1972B5

open EuclideanGeometry Set Metric
open PutnamBench

namespace Thsis.Unit93

private lemma collinear_of_cos_angle_eq_one {P Q R : EuclideanSpace ℝ (Fin 3)}
    (hPQ : P ≠ Q) (hRQ : R ≠ Q) (hcos : Real.cos (∠ P Q R) = 1) :
    Collinear ℝ ({P, Q, R} : Set (EuclideanSpace ℝ (Fin 3))) := by
  have h_ang : ∠ P Q R = 0 := by
    have h0 : 0 ≤ ∠ P Q R := angle_nonneg _ _ _
    have hpi : ∠ P Q R ≤ Real.pi := angle_le_pi _ _ _
    exact Real.injOn_cos ⟨h0, hpi⟩ ⟨le_rfl, Real.pi_pos.le⟩ (by simpa using hcos)
  change InnerProductGeometry.angle (P -ᵥ Q) (R -ᵥ Q) = 0 at h_ang
  rw [InnerProductGeometry.angle_eq_zero_iff] at h_ang
  obtain ⟨r, hr_pos, hr_eq⟩ := h_ang.2
  have h1 : P - Q = (r⁻¹) • (R - Q) := by
    rw [vsub_eq_sub, vsub_eq_sub] at hr_eq
    rw [hr_eq, smul_smul, inv_mul_cancel₀ hr_pos.ne', one_smul]
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨Q, R - Q, fun X hX => ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hX
  rcases hX with rfl | rfl | rfl
  · refine ⟨r⁻¹, ?_⟩
    rw [← h1, vadd_eq_add, sub_add_cancel]
  · refine ⟨0, ?_⟩
    simp
  · refine ⟨1, ?_⟩
    simp

private lemma inversion_dist {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x y : V} (hx : x ≠ 0) (hy : y ≠ 0) :
    dist (‖x‖⁻¹ ^ 2 • x) (‖y‖⁻¹ ^ 2 • y) = dist x y / (‖x‖ * ‖y‖) := by
  have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hny : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  rw [dist_eq_norm, dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _),
    ← Real.sqrt_sq (div_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))]
  congr 1
  rw [div_pow, mul_pow, norm_sub_sq_real, norm_sub_sq_real]
  simp only [norm_smul, norm_pow, norm_inv, norm_norm, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real]
  field_simp [hnx, hny]
  ring

private lemma coplanar_of_dist_add_eq {A B C D : EuclideanSpace ℝ (Fin 3)}
    {u' v' w' : EuclideanSpace ℝ (Fin 3)}
    (hu : ∃ c₁ : ℝ, c₁ ≠ 0 ∧ B - A = c₁ • u')
    (hv : ∃ c₂ : ℝ, c₂ ≠ 0 ∧ C - A = c₂ • v')
    (hw : ∃ c₃ : ℝ, c₃ ≠ 0 ∧ D - A = c₃ • w')
    (h_add : dist u' v' + dist v' w' = dist u' w') :
    Coplanar ℝ ({A, B, C, D} : Set (EuclideanSpace ℝ (Fin 3))) := by
  have h_col : Collinear ℝ ({u', v', w'} : Set (EuclideanSpace ℝ (Fin 3))) := by
    by_cases huv : u' = v'
    · subst huv
      have : ({u', u', w'} : Set (EuclideanSpace ℝ (Fin 3))) = {u', w'} := by ext; simp
      rw [this]; exact collinear_pair ℝ u' w'
    · by_cases hvw : v' = w'
      · subst hvw
        have : ({u', v', v'} : Set (EuclideanSpace ℝ (Fin 3))) = {u', v'} := by ext; simp
        rw [this]; exact collinear_pair ℝ u' v'
      · have h1 : ‖v' - u'‖ + ‖w' - v'‖ = ‖w' - u'‖ := by
          simpa [dist_eq_norm, norm_sub_rev] using h_add
        have h_eq : (w' - u') = (v' - u') + (w' - v') := by abel
        rw [h_eq] at h1
        have h_inner : inner ℝ (v' - u') (w' - v') = ‖v' - u'‖ * ‖w' - v'‖ := by
          have hsq : ‖(v' - u') + (w' - v')‖ ^ 2 = (‖v' - u'‖ + ‖w' - v'‖) ^ 2 := by rw [h1]
          rw [norm_add_sq_real] at hsq
          linarith only [hsq]
        have h_pos1 : 0 < ‖v' - u'‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm huv))
        have h_pos2 : 0 < ‖w' - v'‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hvw))
        have h_smul : (‖w' - v'‖) • (v' - u') = (‖v' - u'‖) • (w' - v') := by
          rw [← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff]
          rw [norm_sub_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right]
          simp only [Real.norm_eq_abs, abs_of_pos h_pos1, abs_of_pos h_pos2, RCLike.conj_to_real]
          rw [h_inner]
          ring
        rw [collinear_iff_exists_forall_eq_smul_vadd]
        refine ⟨u', v' - u', fun X hX => ?_⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hX
        rcases hX with rfl | rfl | hX
        · exact ⟨0, by simp⟩
        · exact ⟨1, by simp⟩
        · refine ⟨1 + ‖w' - v'‖ / ‖v' - u'‖, ?_⟩
          have h_wv : w' - v' = (‖w' - v'‖ / ‖v' - u'‖) • (v' - u') := by
            rw [div_eq_mul_inv, mul_comm, mul_smul, h_smul, smul_smul, inv_mul_cancel₀ h_pos1.ne', one_smul]
          rw [hX, vadd_eq_add, add_smul, one_smul, ← h_wv]
          abel
  have h_cop : Coplanar ℝ ({0, u', v', w'} : Set (EuclideanSpace ℝ (Fin 3))) := by
    have hset : ({0, u', v', w'} : Set (EuclideanSpace ℝ (Fin 3))) = insert 0 {u', v', w'} := rfl
    rw [hset]
    exact h_col.coplanar_insert 0
  obtain ⟨c₁, hc₁, hBA⟩ := hu
  obtain ⟨c₂, hc₂, hCA⟩ := hv
  obtain ⟨c₃, hc₃, hDA⟩ := hw
  rw [coplanar_iff_finrank_le_two] at h_cop ⊢
  have h_span_eq : vectorSpan ℝ ({A, B, C, D} : Set (EuclideanSpace ℝ (Fin 3))) =
      vectorSpan ℝ ({0, u', v', w'} : Set (EuclideanSpace ℝ (Fin 3))) := by
    rw [vectorSpan_eq_span_vsub_set_left ℝ (by simp : A ∈ ({A, B, C, D} : Set _))]
    rw [vectorSpan_eq_span_vsub_set_left ℝ (by simp : (0 : EuclideanSpace ℝ (Fin 3)) ∈ ({0, u', v', w'} : Set _))]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro x ⟨P, hP, rfl⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hP
      dsimp only
      rcases hP with hP | hP | hP | hP
      · rw [hP]; simp
      · rw [hP, vsub_eq_sub, show A - B = c₁ • ((0 : EuclideanSpace ℝ (Fin 3)) -ᵥ u') by
          rw [vsub_eq_sub, zero_sub, smul_neg, ← hBA, neg_sub]]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨u', by simp, rfl⟩)
      · rw [hP, vsub_eq_sub, show A - C = c₂ • ((0 : EuclideanSpace ℝ (Fin 3)) -ᵥ v') by
          rw [vsub_eq_sub, zero_sub, smul_neg, ← hCA, neg_sub]]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨v', by simp, rfl⟩)
      · rw [hP, vsub_eq_sub, show A - D = c₃ • ((0 : EuclideanSpace ℝ (Fin 3)) -ᵥ w') by
          rw [vsub_eq_sub, zero_sub, smul_neg, ← hDA, neg_sub]]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨w', by simp, rfl⟩)
    · rw [Submodule.span_le]
      rintro x ⟨P, hP, rfl⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hP
      dsimp only
      rcases hP with hP | hP | hP | hP
      · rw [hP]; simp
      · rw [hP, vsub_eq_sub, zero_sub, show -u' = c₁⁻¹ • (A -ᵥ B) by
          rw [vsub_eq_sub, ← neg_sub B A, hBA, smul_neg, smul_smul, inv_mul_cancel₀ hc₁, one_smul]]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨B, by simp, rfl⟩)
      · rw [hP, vsub_eq_sub, zero_sub, show -v' = c₂⁻¹ • (A -ᵥ C) by
          rw [vsub_eq_sub, ← neg_sub C A, hCA, smul_neg, smul_smul, inv_mul_cancel₀ hc₂, one_smul]]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨C, by simp, rfl⟩)
      · rw [hP, vsub_eq_sub, zero_sub, show -w' = c₃⁻¹ • (A -ᵥ D) by
          rw [vsub_eq_sub, ← neg_sub D A, hDA, smul_neg, smul_smul, inv_mul_cancel₀ hc₃, one_smul]]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨D, by simp, rfl⟩)
  rw [h_span_eq]
  exact h_cop

/-- Unit 93: PutnamBench.putnam_1972_b5 (Putnam 1972 B5). Prove exactly this statement; do not change it. -/
theorem proof (A B C D : EuclideanSpace ℝ (Fin 3))
(hnonplanar : ¬Coplanar ℝ {A, B, C, D})
(hangles : ∠ A B C = ∠ C D A ∧ ∠ B C D = ∠ D A B)
: dist A B = dist C D ∧ dist B C = dist D A := by
  have hAC_ne : A ≠ C := by
    intro h; apply hnonplanar; subst h
    have : ({A, B, A, D} : Set (EuclideanSpace ℝ (Fin 3))) = {A, B, D} := by ext; simp; tauto
    rw [this]; exact coplanar_triple ℝ A B D
  have hBD_ne : B ≠ D := by
    intro h; apply hnonplanar; subst h
    have : ({A, B, C, B} : Set (EuclideanSpace ℝ (Fin 3))) = {A, B, C} := by ext; simp; tauto
    rw [this]; exact coplanar_triple ℝ A B C
  have hAB_ne : A ≠ B := by
    intro h; apply hnonplanar; subst h
    have : ({A, A, C, D} : Set (EuclideanSpace ℝ (Fin 3))) = {A, C, D} := by ext; simp
    rw [this]; exact coplanar_triple ℝ A C D
  have hBC_ne : B ≠ C := by
    intro h; apply hnonplanar; subst h
    have : ({A, B, B, D} : Set (EuclideanSpace ℝ (Fin 3))) = {A, B, D} := by ext; simp
    rw [this]; exact coplanar_triple ℝ A B D
  have hCD_ne : C ≠ D := by
    intro h; apply hnonplanar; subst h
    have : ({A, B, C, C} : Set (EuclideanSpace ℝ (Fin 3))) = {A, B, C} := by ext; simp
    rw [this]; exact coplanar_triple ℝ A B C
  have hDA_ne : D ≠ A := by
    intro h; apply hnonplanar; subst h
    have : ({D, B, C, D} : Set (EuclideanSpace ℝ (Fin 3))) = {D, B, C} := by ext; simp; tauto
    rw [this]; exact coplanar_triple ℝ D B C
  let a := dist A B
  let b := dist B C
  let c := dist C D
  let d := dist D A
  let p := dist A C
  let q := dist B D
  have ha_pos : 0 < a := dist_pos.mpr hAB_ne
  have hb_pos : 0 < b := dist_pos.mpr hBC_ne
  have hc_pos : 0 < c := dist_pos.mpr hCD_ne
  have hd_pos : 0 < d := dist_pos.mpr hDA_ne
  have hp_pos : 0 < p := dist_pos.mpr hAC_ne
  have hq_pos : 0 < q := dist_pos.mpr hBD_ne
  let x := Real.cos (∠ A B C)
  let y := Real.cos (∠ B C D)
  have hp1 : p ^ 2 = a ^ 2 + b ^ 2 - 2 * a * b * x := by
    have h := dist_sq_eq_dist_sq_add_dist_sq_sub_two_mul_dist_mul_dist_mul_cos_angle A B C
    simpa [p, a, b, x, dist_comm, sq] using h
  have hp2 : p ^ 2 = c ^ 2 + d ^ 2 - 2 * c * d * x := by
    have h := dist_sq_eq_dist_sq_add_dist_sq_sub_two_mul_dist_mul_dist_mul_cos_angle C D A
    rw [← hangles.1] at h
    simpa [p, c, d, x, dist_comm, sq] using h
  have hq1 : q ^ 2 = b ^ 2 + c ^ 2 - 2 * b * c * y := by
    have h := dist_sq_eq_dist_sq_add_dist_sq_sub_two_mul_dist_mul_dist_mul_cos_angle B C D
    simpa [q, b, c, y, dist_comm, sq] using h
  have hq2 : q ^ 2 = d ^ 2 + a ^ 2 - 2 * d * a * y := by
    have h := dist_sq_eq_dist_sq_add_dist_sq_sub_two_mul_dist_mul_dist_mul_cos_angle D A B
    rw [← hangles.2] at h
    simpa [q, d, a, y, dist_comm, sq] using h
  have hP_id : (a * b - c * d) * p ^ 2 = (a * c - b * d) * (b * c - a * d) := by
    calc (a * b - c * d) * p ^ 2
        = a * b * p ^ 2 - c * d * p ^ 2 := by ring
      _ = a * b * (c ^ 2 + d ^ 2 - 2 * c * d * x) - c * d * (a ^ 2 + b ^ 2 - 2 * a * b * x) := by
            conv_lhs => lhs; rw [hp2]
            conv_lhs => rhs; rw [hp1]
      _ = (a * c - b * d) * (b * c - a * d) := by ring
  have hQ_id : (b * c - a * d) * q ^ 2 = (a * c - b * d) * (a * b - c * d) := by
    calc (b * c - a * d) * q ^ 2
        = b * c * q ^ 2 - a * d * q ^ 2 := by ring
      _ = b * c * (d ^ 2 + a ^ 2 - 2 * d * a * y) - a * d * (b ^ 2 + c ^ 2 - 2 * b * c * y) := by
            conv_lhs => lhs; rw [hq2]
            conv_lhs => rhs; rw [hq1]
      _ = (a * c - b * d) * (a * b - c * d) := by ring
  by_cases hab_cd : a * b = c * d
  · have h_sq : a ^ 2 + b ^ 2 = c ^ 2 + d ^ 2 := by
      have hx1 : 2 * a * b * x = 2 * c * d * x := by linear_combination 2 * x * hab_cd
      linarith only [hp1, hp2, hx1]
    have h_sum : (a + b) ^ 2 = (c + d) ^ 2 := by linarith only [hab_cd, h_sq, show (a + b) ^ 2 = a ^ 2 + b ^ 2 + 2 * (a * b) by ring, show (c + d) ^ 2 = c ^ 2 + d ^ 2 + 2 * (c * d) by ring]
    have h_diff : (a - b) ^ 2 = (c - d) ^ 2 := by linarith only [hab_cd, h_sq, show (a - b) ^ 2 = a ^ 2 + b ^ 2 - 2 * (a * b) by ring, show (c - d) ^ 2 = c ^ 2 + d ^ 2 - 2 * (c * d) by ring]
    have hab_eq : a + b = c + d := by
      have h1 : 0 ≤ a + b := by linarith only [ha_pos, hb_pos]
      have h2 : 0 ≤ c + d := by linarith only [hc_pos, hd_pos]
      nlinarith only [h_sum, h1, h2]
    rcases eq_or_eq_neg_of_sq_eq_sq (a - b) (c - d) h_diff with h1 | h1
    · exact ⟨by linarith only [hab_eq, h1], by linarith only [hab_eq, h1]⟩
    · have had : a = d := by linarith only [hab_eq, h1]
      have hbc : b = c := by linarith only [hab_eq, h1]
      have h_y : (b ^ 2 - a ^ 2) * (1 - y) = 0 := by
        have hq1' : q ^ 2 = 2 * b ^ 2 - 2 * b ^ 2 * y := by
          rw [hq1, hbc]; ring
        have hq2' : q ^ 2 = 2 * a ^ 2 - 2 * a ^ 2 * y := by
          rw [hq2, had]; ring
        linarith only [hq1', hq2', show (b ^ 2 - a ^ 2) * (1 - y) = b ^ 2 - a ^ 2 - (b ^ 2 - a ^ 2) * y by ring]
      rcases mul_eq_zero.mp h_y with hba | hy1
      · have hba' : b = a := by nlinarith only [hba, ha_pos, hb_pos]
        exact ⟨by linarith only [hba', hbc], by linarith only [hba', had]⟩
      · exfalso
        apply hnonplanar
        have hy_eq : Real.cos (∠ B C D) = 1 := by linarith only [hy1, show y = Real.cos (∠ B C D) from rfl]
        have hcol : Collinear ℝ ({B, C, D} : Set (EuclideanSpace ℝ (Fin 3))) :=
          collinear_of_cos_angle_eq_one hBC_ne hCD_ne.symm hy_eq
        have hcop := hcol.coplanar_insert A
        have hset : ({A, B, C, D} : Set (EuclideanSpace ℝ (Fin 3))) = insert A {B, C, D} := rfl
        rw [hset]
        exact hcop
  · by_cases hbc_ad : b * c = a * d
    · have h_sq : b ^ 2 + c ^ 2 = d ^ 2 + a ^ 2 := by
        have hy1 : 2 * b * c * y = 2 * d * a * y := by linear_combination 2 * y * hbc_ad
        linarith only [hq1, hq2, hy1]
      have h_sum : (b + c) ^ 2 = (d + a) ^ 2 := by linarith only [hbc_ad, h_sq, show (b + c) ^ 2 = b ^ 2 + c ^ 2 + 2 * (b * c) by ring, show (d + a) ^ 2 = d ^ 2 + a ^ 2 + 2 * (d * a) by ring]
      have h_diff : (b - c) ^ 2 = (d - a) ^ 2 := by linarith only [hbc_ad, h_sq, show (b - c) ^ 2 = b ^ 2 + c ^ 2 - 2 * (b * c) by ring, show (d - a) ^ 2 = d ^ 2 + a ^ 2 - 2 * (d * a) by ring]
      have hbc_eq : b + c = d + a := by
        have h1 : 0 ≤ b + c := by linarith only [hb_pos, hc_pos]
        have h2 : 0 ≤ d + a := by linarith only [hd_pos, ha_pos]
        nlinarith only [h_sum, h1, h2]
      rcases eq_or_eq_neg_of_sq_eq_sq (b - c) (d - a) h_diff with h1 | h1
      · exact ⟨by linarith only [hbc_eq, h1], by linarith only [hbc_eq, h1]⟩
      · have hba : b = a := by linarith only [hbc_eq, h1]
        have hcd : c = d := by linarith only [hbc_eq, h1]
        have h_x : (a ^ 2 - c ^ 2) * (1 - x) = 0 := by
          have hp1' : p ^ 2 = 2 * a ^ 2 - 2 * a ^ 2 * x := by
            rw [hp1, hba]; ring
          have hp2' : p ^ 2 = 2 * c ^ 2 - 2 * c ^ 2 * x := by
            rw [hp2, hcd]; ring
          linarith only [hp1', hp2', show (a ^ 2 - c ^ 2) * (1 - x) = a ^ 2 - c ^ 2 - (a ^ 2 - c ^ 2) * x by ring]
        rcases mul_eq_zero.mp h_x with hac | hx1
        · have hac' : a = c := by nlinarith only [hac, ha_pos, hc_pos]
          exact ⟨hac', by linarith only [hac', hba, hcd]⟩
        · exfalso
          apply hnonplanar
          have hx_eq : Real.cos (∠ A B C) = 1 := by linarith only [hx1, show x = Real.cos (∠ A B C) from rfl]
          have hcol : Collinear ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 3))) :=
            collinear_of_cos_angle_eq_one hAB_ne hBC_ne.symm hx_eq
          have hcop := hcol.coplanar_insert D
          have hset : ({A, B, C, D} : Set (EuclideanSpace ℝ (Fin 3))) = insert D {A, B, C} := by
            ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
          rw [hset]
          exact hcop
    · exfalso
      have h_mul : (a * b - c * d) * (b * c - a * d) * (p ^ 2 * q ^ 2 - (a * c - b * d) ^ 2) = 0 := by
        calc (a * b - c * d) * (b * c - a * d) * (p ^ 2 * q ^ 2 - (a * c - b * d) ^ 2)
            = ((a * b - c * d) * p ^ 2) * ((b * c - a * d) * q ^ 2) -
                (a * b - c * d) * (b * c - a * d) * (a * c - b * d) ^ 2 := by ring
          _ = ((a * c - b * d) * (b * c - a * d)) * ((a * c - b * d) * (a * b - c * d)) -
                (a * b - c * d) * (b * c - a * d) * (a * c - b * d) ^ 2 := by rw [hP_id, hQ_id]
          _ = 0 := by ring
      have h_ne0 : (a * b - c * d) * (b * c - a * d) ≠ 0 :=
        mul_ne_zero (sub_ne_zero.mpr hab_cd) (sub_ne_zero.mpr hbc_ad)
      have h_ptol_sq : (p * q) ^ 2 = (a * c - b * d) ^ 2 := by
        have h0 := (mul_eq_zero.mp h_mul).resolve_left h_ne0
        linarith only [h0, show (p * q) ^ 2 = p ^ 2 * q ^ 2 by ring]
      let u := B - A
      let v := C - A
      let w := D - A
      have hu_ne : u ≠ 0 := sub_ne_zero.mpr hAB_ne.symm
      have hv_ne : v ≠ 0 := sub_ne_zero.mpr hAC_ne.symm
      have hw_ne : w ≠ 0 := sub_ne_zero.mpr hDA_ne
      let u' := ‖u‖⁻¹ ^ 2 • u
      let v' := ‖v‖⁻¹ ^ 2 • v
      let w' := ‖w‖⁻¹ ^ 2 • w
      have hu_norm : ‖u‖ = a := by simp [u, a, dist_eq_norm, norm_sub_rev]
      have hv_norm : ‖v‖ = p := by simp [v, p, dist_eq_norm, norm_sub_rev]
      have hw_norm : ‖w‖ = d := by simp [w, d, dist_eq_norm]
      have hduv : dist u' v' = b / (a * p) := by
        rw [inversion_dist hu_ne hv_ne, hu_norm, hv_norm]
        congr 1
        rw [dist_eq_norm, show u - v = B - C by dsimp [u, v]; abel, ← dist_eq_norm]
      have hdvw : dist v' w' = c / (p * d) := by
        rw [inversion_dist hv_ne hw_ne, hv_norm, hw_norm]
        congr 1
        rw [dist_eq_norm, show v - w = C - D by dsimp [v, w]; abel, ← dist_eq_norm]
      have hduw : dist u' w' = q / (a * d) := by
        rw [inversion_dist hu_ne hw_ne, hu_norm, hw_norm]
        congr 1
        rw [dist_eq_norm, show u - w = B - D by dsimp [u, w]; abel, ← dist_eq_norm]
      have hu_rep : ∃ c₁ : ℝ, c₁ ≠ 0 ∧ B - A = c₁ • u' :=
        ⟨‖u‖ ^ 2, pow_ne_zero 2 (norm_ne_zero_iff.mpr hu_ne), by
          dsimp [u', u]; rw [smul_smul, inv_pow, mul_inv_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hu_ne)), one_smul]⟩
      have hv_rep : ∃ c₂ : ℝ, c₂ ≠ 0 ∧ C - A = c₂ • v' :=
        ⟨‖v‖ ^ 2, pow_ne_zero 2 (norm_ne_zero_iff.mpr hv_ne), by
          dsimp [v', v]; rw [smul_smul, inv_pow, mul_inv_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hv_ne)), one_smul]⟩
      have hw_rep : ∃ c₃ : ℝ, c₃ ≠ 0 ∧ D - A = c₃ • w' :=
        ⟨‖w‖ ^ 2, pow_ne_zero 2 (norm_ne_zero_iff.mpr hw_ne), by
          dsimp [w', w]; rw [smul_smul, inv_pow, mul_inv_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hw_ne)), one_smul]⟩
      apply hnonplanar
      rcases eq_or_eq_neg_of_sq_eq_sq (p * q) (a * c - b * d) h_ptol_sq with hpt | hpt
      · have h_add : dist v' u' + dist u' w' = dist v' w' := by
          rw [dist_comm v' u', hduv, hduw, hdvw]
          field_simp [ha_pos.ne', hp_pos.ne', hd_pos.ne']
          linear_combination hpt
        have hcop := coplanar_of_dist_add_eq hv_rep hu_rep hw_rep h_add
        have hset : ({A, B, C, D} : Set (EuclideanSpace ℝ (Fin 3))) = {A, C, B, D} := by
          ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
        rw [hset]
        exact hcop
      · have h_add : dist u' w' + dist w' v' = dist u' v' := by
          rw [dist_comm w' v', hduw, hdvw, hduv]
          field_simp [ha_pos.ne', hp_pos.ne', hd_pos.ne']
          linear_combination hpt
        have hcop := coplanar_of_dist_add_eq hu_rep hw_rep hv_rep h_add
        have hset : ({A, B, C, D} : Set (EuclideanSpace ℝ (Fin 3))) = {A, B, D, C} := by
          rw [Set.pair_comm C D]
        rw [hset]
        exact hcop

end Thsis.Unit93
