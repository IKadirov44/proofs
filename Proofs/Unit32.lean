import Statements.PutnamBench.Putnam1965B6

open EuclideanGeometry Topology Filter Complex SimpleGraph.Walk
open PutnamBench

namespace Thsis.Unit32

/-- Unit 32: PutnamBench.putnam_1965_b6 (Putnam 1965 B6). Prove exactly this statement; do not change it. -/
theorem proof (A B C D : EuclideanSpace ℝ (Fin 2))
    (S : Set (EuclideanSpace ℝ (Fin 2)))
    (hS : S = {A, B, C, D})
    (hdistinct : S.ncard = 4)
    (through : (ℝ × (EuclideanSpace ℝ (Fin 2))) → (EuclideanSpace ℝ (Fin 2)) → Prop)
    (through_def : through = fun (r, P) => fun Q => dist P Q = r)
    (hABCD : ∀ r s : ℝ, ∀ P Q,
      through (r, P) A ∧ through (r, P) B ∧ through (s, Q) C ∧ through (s, Q) D →
      ∃ I, through (r, P) I ∧ through (s, Q) I) :
    Collinear ℝ S ∨ ∃ r : ℝ, ∃ P, ∀ Q ∈ S, through (r, P) Q := by
  have hAB_ne : A ≠ B := by
    intro h
    subst h
    have hsub : S = {A, C, D} := by
      rw [hS]
      ext x
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    rw [hsub] at hdistinct
    have hle : ({A, C, D} : Set (EuclideanSpace ℝ (Fin 2))).ncard ≤ 3 := by
      calc ({A, C, D} : Set _).ncard ≤ ({C, D} : Set _).ncard + 1 := Set.ncard_insert_le _ _
        _ ≤ ({D} : Set _).ncard + 1 + 1 := by linarith [Set.ncard_insert_le C ({D} : Set _)]
        _ = 3 := by simp
    omega
  have hCD_ne : C ≠ D := by
    intro h
    subst h
    have hsub : S = {A, B, C} := by
      rw [hS]
      ext x
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    rw [hsub] at hdistinct
    have hle : ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2))).ncard ≤ 3 := by
      calc ({A, B, C} : Set _).ncard ≤ ({B, C} : Set _).ncard + 1 := Set.ncard_insert_le _ _
        _ ≤ ({C} : Set _).ncard + 1 + 1 := by linarith [Set.ncard_insert_le B ({C} : Set _)]
        _ = 3 := by simp
    omega
  have hdist_sq : ∀ X Y : EuclideanSpace ℝ (Fin 2),
      dist X Y ^ 2 = (X 0 - Y 0) ^ 2 + (X 1 - Y 1) ^ 2 := by
    intro X Y
    rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
    simp [Real.dist_eq]
  have hdist_eq_iff : ∀ P X Y : EuclideanSpace ℝ (Fin 2),
      dist P X = dist P Y ↔ (P 0 - X 0) ^ 2 + (P 1 - X 1) ^ 2 = (P 0 - Y 0) ^ 2 + (P 1 - Y 1) ^ 2 := by
    intro P X Y
    constructor
    · intro h
      have := congrArg (· ^ 2) h
      rwa [hdist_sq, hdist_sq] at this
    · intro h
      have hsq : dist P X ^ 2 = dist P Y ^ 2 := by rw [hdist_sq, hdist_sq, h]
      nlinarith [dist_nonneg (x := P) (y := X), dist_nonneg (x := P) (y := Y)]
  set v0 : ℝ := B 0 - A 0
  set v1 : ℝ := B 1 - A 1
  set w0 : ℝ := D 0 - C 0
  set w1 : ℝ := D 1 - C 1
  set det : ℝ := v0 * w1 - v1 * w0
  by_cases hdet : det ≠ 0
  · right
    set c1 : ℝ := (B 0 ^ 2 + B 1 ^ 2 - A 0 ^ 2 - A 1 ^ 2) / 2
    set c2 : ℝ := (D 0 ^ 2 + D 1 ^ 2 - C 0 ^ 2 - C 1 ^ 2) / 2
    let P : EuclideanSpace ℝ (Fin 2) :=
      WithLp.equiv 2 (Fin 2 → ℝ) |>.symm ![((c1 * w1 - c2 * v1) / det), ((v0 * c2 - w0 * c1) / det)]
    have hP0 : P 0 = (c1 * w1 - c2 * v1) / det := rfl
    have hP1 : P 1 = (v0 * c2 - w0 * c1) / det := rfl
    have hlin1 : P 0 * v0 + P 1 * v1 = c1 := by
      rw [hP0, hP1]
      field_simp [hdet]
      dsimp [det]
      ring
    have hlin2 : P 0 * w0 + P 1 * w1 = c2 := by
      rw [hP0, hP1]
      field_simp [hdet]
      dsimp [det]
      ring
    have hPAB : dist P A = dist P B := by
      rw [hdist_eq_iff]
      dsimp [c1, v0, v1] at hlin1
      linarith
    have hPCD : dist P C = dist P D := by
      rw [hdist_eq_iff]
      dsimp [c2, w0, w1] at hlin2
      linarith
    have hI := hABCD (dist P A) (dist P C) P P
    rw [through_def] at hI
    dsimp only at hI
    obtain ⟨I, hIA, hIC⟩ := hI ⟨rfl, hPAB.symm, rfl, hPCD.symm⟩
    have hr_eq : dist P A = dist P C := hIA.symm.trans hIC
    refine ⟨dist P A, P, fun Q hQ => ?_⟩
    rw [hS] at hQ
    rw [through_def]
    dsimp only
    rcases hQ with rfl | rfl | rfl | rfl
    · rfl
    · exact hPAB.symm
    · exact hr_eq.symm
    · exact hPCD.symm.trans hr_eq.symm
  · push Not at hdet
    have hv_nz : v0 ^ 2 + v1 ^ 2 > 0 := by
      have hne : v0 ≠ 0 ∨ v1 ≠ 0 := by
        by_contra h
        push Not at h
        apply hAB_ne
        ext i
        fin_cases i
        · change A 0 = B 0; dsimp [v0] at h; linarith
        · change A 1 = B 1; dsimp [v1] at h; linarith
      rcases hne with h | h <;> positivity
    set h : ℝ := (C 0 - A 0) * (-v1) + (C 1 - A 1) * v0
    by_cases hh : h = 0
    · left
      rw [collinear_iff_of_mem (p₀ := A) (by rw [hS]; simp)]
      refine ⟨B - A, fun X hX => ?_⟩
      have hX_perp : (X 0 - A 0) * (-v1) + (X 1 - A 1) * v0 = 0 := by
        rw [hS] at hX
        rcases hX with rfl | rfl | rfl | rfl
        · ring
        · dsimp [v0, v1]; ring
        · exact hh
        · dsimp [h, det, v0, v1, w0, w1] at hh hdet ⊢
          linarith
      refine ⟨((X 0 - A 0) * v0 + (X 1 - A 1) * v1) / (v0 ^ 2 + v1 ^ 2), ?_⟩
      ext i
      have hv_ne : v0 ^ 2 + v1 ^ 2 ≠ 0 := ne_of_gt hv_nz
      fin_cases i
      · change X 0 = (((X 0 - A 0) * v0 + (X 1 - A 1) * v1) / (v0 ^ 2 + v1 ^ 2)) * v0 + A 0
        field_simp [hv_ne]
        linear_combination -v1 * hX_perp
      · change X 1 = (((X 0 - A 0) * v0 + (X 1 - A 1) * v1) / (v0 ^ 2 + v1 ^ 2)) * v1 + A 1
        field_simp [hv_ne]
        linear_combination v0 * hX_perp
    · exfalso
      let u0 : EuclideanSpace ℝ (Fin 2) :=
        (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![-v1, v0]
      have hu0_norm_sq : ‖u0‖ ^ 2 = v0 ^ 2 + v1 ^ 2 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
        simp [u0]
        ring
      have hu0_pos : 0 < ‖u0‖ := by
        by_contra hle
        have h0 : ‖u0‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg _)
        rw [h0] at hu0_norm_sq
        linarith
      let sgn : ℝ := if 0 < h then 1 else -1
      let u : EuclideanSpace ℝ (Fin 2) := (sgn / ‖u0‖) • u0
      have hu_norm : ‖u‖ = 1 := by
        dsimp [u]
        rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hu0_pos]
        have hsgn : |sgn| = 1 := by dsimp [sgn]; split_ifs <;> norm_num
        rw [hsgn, one_div_mul_cancel (ne_of_gt hu0_pos)]
      have hu_inner : ∀ X : EuclideanSpace ℝ (Fin 2),
          @inner ℝ _ _ X u = (sgn / ‖u0‖) * (X 0 * (-v1) + X 1 * v0) := by
        intro X
        dsimp [u]
        rw [inner_smul_right, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
        simp only [u0, WithLp.equiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one, star_trivial]
        ring
      have hu_AB : @inner ℝ _ _ (B - A) u = 0 := by
        rw [hu_inner]
        simp only [PiLp.sub_apply]
        dsimp [v0, v1]
        ring
      have hu_CD : @inner ℝ _ _ (D - C) u = 0 := by
        rw [hu_inner]
        simp only [PiLp.sub_apply]
        have h0 : (D 0 - C 0) * -v1 + (D 1 - C 1) * v0 = 0 := by
          dsimp [det, v0, v1, w0, w1] at hdet ⊢
          linarith
        rw [h0, mul_zero]
      let M_AB : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • (A + B)
      let M_CD : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • (C + D)
      set h' : ℝ := @inner ℝ _ _ (M_CD - M_AB) u
      have hh'_pos : 0 < h' := by
        have heq : M_CD - M_AB = (C - A) + (1 / 2 : ℝ) • (D - C) - (1 / 2 : ℝ) • (B - A) := by
          dsimp [M_AB, M_CD]; module
        dsimp [h']
        rw [heq, inner_sub_left, inner_add_left, inner_smul_left, inner_smul_left, hu_CD, hu_AB]
        simp only [mul_zero, add_zero, sub_zero]
        rw [hu_inner]
        simp only [PiLp.sub_apply]
        have hpos_div : 0 < 1 / ‖u0‖ := one_div_pos.mpr hu0_pos
        change 0 < sgn / ‖u0‖ * h
        dsimp [sgn]
        split_ifs with hpos
        · exact mul_pos hpos_div hpos
        · have hneg : h < 0 := lt_of_le_of_ne (not_lt.mp hpos) hh
          rw [neg_div, neg_mul, neg_pos]
          exact mul_neg_of_pos_of_neg hpos_div hneg
      set a : ℝ := ‖M_AB - A‖
      set c : ℝ := ‖M_CD - C‖
      set T : ℝ := (a ^ 2 + c ^ 2) / (2 * h') + 1
      have hT_pos : 0 < T := by
        have h1 : 0 ≤ (a ^ 2 + c ^ 2) / (2 * h') :=
          div_nonneg (add_nonneg (sq_nonneg a) (sq_nonneg c)) (by linarith)
        dsimp [T]
        linarith
      let P : EuclideanSpace ℝ (Fin 2) := M_AB - T • u
      let Q : EuclideanSpace ℝ (Fin 2) := M_CD + T • u
      have hPAB : dist P A = dist P B := by
        rw [dist_eq_norm, dist_eq_norm]
        have h1 : P - A = (1 / 2 : ℝ) • (B - A) - T • u := by dsimp [P, M_AB]; module
        have h2 : P - B = -((1 / 2 : ℝ) • (B - A)) - T • u := by dsimp [P, M_AB]; module
        have hsq : ‖P - A‖ ^ 2 = ‖P - B‖ ^ 2 := by
          rw [h1, h2, norm_sub_sq_real, norm_sub_sq_real, norm_neg, inner_neg_left,
              inner_smul_left, inner_smul_right, hu_AB]
          ring
        nlinarith [norm_nonneg (P - A), norm_nonneg (P - B)]
      have hPCD : dist Q C = dist Q D := by
        rw [dist_eq_norm, dist_eq_norm]
        have h1 : Q - C = (1 / 2 : ℝ) • (D - C) + T • u := by dsimp [Q, M_CD]; module
        have h2 : Q - D = -((1 / 2 : ℝ) • (D - C)) + T • u := by dsimp [Q, M_CD]; module
        have hsq : ‖Q - C‖ ^ 2 = ‖Q - D‖ ^ 2 := by
          rw [h1, h2, norm_add_sq_real, norm_add_sq_real, norm_neg, inner_neg_left,
              inner_smul_left, inner_smul_right, hu_CD]
          ring
        nlinarith [norm_nonneg (Q - C), norm_nonneg (Q - D)]
      have hr_le : dist P A ≤ T + a ^ 2 / (2 * T) := by
        rw [dist_eq_norm]
        have h1 : P - A = (M_AB - A) - T • u := by dsimp [P]; module
        have hperp : @inner ℝ _ _ (M_AB - A) u = 0 := by
          have : M_AB - A = (1 / 2 : ℝ) • (B - A) := by dsimp [M_AB]; module
          rw [this, inner_smul_left, hu_AB]
          ring
        have hsq : ‖P - A‖ ^ 2 = T ^ 2 + a ^ 2 := by
          rw [h1, norm_sub_sq_real, inner_smul_right, hperp, norm_smul, Real.norm_eq_abs,
              abs_of_pos hT_pos, hu_norm]
          dsimp [a]
          ring
        have h2T_pos : 0 < 2 * T := by linarith
        have h2T_ne : 2 * T ≠ 0 := ne_of_gt h2T_pos
        have hsq_le : ‖P - A‖ ^ 2 ≤ (T + a ^ 2 / (2 * T)) ^ 2 := by
          rw [hsq]
          have hexp : (T + a ^ 2 / (2 * T)) ^ 2 = T ^ 2 + a ^ 2 + (a ^ 2 / (2 * T)) ^ 2 := by
            field_simp [h2T_ne]; ring
          rw [hexp]
          linarith [sq_nonneg (a ^ 2 / (2 * T))]
        have hrhs_nn : 0 ≤ T + a ^ 2 / (2 * T) :=
          add_nonneg (le_of_lt hT_pos) (div_nonneg (sq_nonneg a) (le_of_lt h2T_pos))
        nlinarith [norm_nonneg (P - A)]
      have hs_le : dist Q C ≤ T + c ^ 2 / (2 * T) := by
        rw [dist_eq_norm]
        have h1 : Q - C = (M_CD - C) + T • u := by dsimp [Q]; module
        have hperp : @inner ℝ _ _ (M_CD - C) u = 0 := by
          have : M_CD - C = (1 / 2 : ℝ) • (D - C) := by dsimp [M_CD]; module
          rw [this, inner_smul_left, hu_CD]
          ring
        have hsq : ‖Q - C‖ ^ 2 = T ^ 2 + c ^ 2 := by
          rw [h1, norm_add_sq_real, inner_smul_right, hperp, norm_smul, Real.norm_eq_abs,
              abs_of_pos hT_pos, hu_norm]
          dsimp [c]
          ring
        have h2T_pos : 0 < 2 * T := by linarith
        have h2T_ne : 2 * T ≠ 0 := ne_of_gt h2T_pos
        have hsq_le : ‖Q - C‖ ^ 2 ≤ (T + c ^ 2 / (2 * T)) ^ 2 := by
          rw [hsq]
          have hexp : (T + c ^ 2 / (2 * T)) ^ 2 = T ^ 2 + c ^ 2 + (c ^ 2 / (2 * T)) ^ 2 := by
            field_simp [h2T_ne]; ring
          rw [hexp]
          linarith [sq_nonneg (c ^ 2 / (2 * T))]
        have hrhs_nn : 0 ≤ T + c ^ 2 / (2 * T) :=
          add_nonneg (le_of_lt hT_pos) (div_nonneg (sq_nonneg c) (le_of_lt h2T_pos))
        nlinarith [norm_nonneg (Q - C)]
      have hPQ_ge : 2 * T + h' ≤ dist P Q := by
        rw [dist_comm, dist_eq_norm]
        have hdiff : Q - P = (M_CD - M_AB) + (2 * T) • u := by dsimp [P, Q]; module
        have hin : @inner ℝ _ _ (Q - P) u = h' + 2 * T := by
          rw [hdiff, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu_norm]
          dsimp [h']
          ring
        have hcs := real_inner_le_norm (Q - P) u
        rw [hin, hu_norm, mul_one] at hcs
        linarith
      have hlt : dist P A + dist Q C < dist P Q := by
        have h2T_pos : 0 < 2 * T := by linarith
        have h2h'_pos : 0 < 2 * h' := by linarith
        have hdiv : (a ^ 2 + c ^ 2) / (2 * T) < h' := by
          rw [div_lt_iff₀ h2T_pos]
          have hT_gt : (a ^ 2 + c ^ 2) / (2 * h') < T := by dsimp [T]; linarith
          have : a ^ 2 + c ^ 2 < T * (2 * h') := by
            rwa [div_lt_iff₀ h2h'_pos] at hT_gt
          linarith
        have hadd_div : a ^ 2 / (2 * T) + c ^ 2 / (2 * T) = (a ^ 2 + c ^ 2) / (2 * T) := by ring
        linarith
      have hI := hABCD (dist P A) (dist Q C) P Q
      rw [through_def] at hI
      dsimp only at hI
      obtain ⟨I, hIP, hIQ⟩ := hI ⟨rfl, hPAB.symm, rfl, hPCD.symm⟩
      have htri : dist P Q ≤ dist P I + dist Q I := by
        rw [dist_comm Q I]
        exact dist_triangle P I Q
      linarith

end Thsis.Unit32

