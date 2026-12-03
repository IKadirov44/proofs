import Statements.PutnamBench.Putnam1966A2

open PutnamBench

namespace Thsis.Unit34

/-- Unit 34: PutnamBench.putnam_1966_a2 (Putnam 1966 A2). Prove exactly this statement; do not change it. -/
private noncomputable def det2 (u v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  u 0 * v 1 - u 1 * v 0

private lemma col_pair_of_collinear (P X Y : EuclideanSpace ℝ (Fin 2))
    (hXY : X ≠ Y) (hcol : Collinear ℝ {P, X, Y}) :
    ∃ t1 t2 : ℝ, t1 + t2 = 1 ∧ P = t1 • X + t2 • Y := by
  rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol
  rcases hcol with ⟨p0, v, hv⟩
  obtain ⟨rP, hrP⟩ := hv P (by simp)
  obtain ⟨rX, hrX⟩ := hv X (by simp)
  obtain ⟨rY, hrY⟩ := hv Y (by simp)
  have hrXY : rX ≠ rY := fun h => hXY (by rw [hrX, hrY, h])
  let t2 := (rP - rX) / (rY - rX)
  refine ⟨1 - t2, t2, by ring, ?_⟩
  rw [hrP, hrX, hrY]
  simp only [vadd_eq_add]
  have h_coeff : rP = (1 - t2) * rX + t2 * rY := by
    dsimp only [t2]
    field_simp [sub_ne_zero.mpr hrXY.symm]
    ring
  ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [h_coeff]
  ring

private lemma det2_tangent (I P X Y : EuclideanSpace ℝ (Fin 2)) (r : ℝ)
    (hXY : X ≠ Y) (huniq : ∃! Q, dist I Q = r ∧ Collinear ℝ {Q, X, Y})
    (hP : dist I P = r ∧ Collinear ℝ {P, X, Y}) :
    |det2 (X - I) (Y - I)| = r * dist X Y := by
  have hr0 : 0 ≤ r := hP.1 ▸ dist_nonneg
  have h_orth : inner ℝ (P - I) (Y - X) = 0 := by
    let v := Y - X
    have hv_ne : v ≠ 0 := sub_ne_zero.mpr hXY.symm
    have hv_sq_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv_ne)
    let c := 2 * inner ℝ (P - I) v / ‖v‖ ^ 2
    let P' := P - c • v
    have hP'_col : Collinear ℝ {P', X, Y} := by
      obtain ⟨t1, t2, ht12, hP_eq⟩ := col_pair_of_collinear P X Y hXY hP.2
      rw [collinear_iff_exists_forall_eq_smul_vadd]
      refine ⟨X, v, fun Z hZ => ?_⟩
      rcases hZ with rfl | rfl | rfl
      · refine ⟨t2 - c, ?_⟩
        simp only [vadd_eq_add]
        ext i
        have hPi := congr_arg (fun w : EuclideanSpace ℝ (Fin 2) => w i) hP_eq
        simp only [P', v, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hPi ⊢
        have hX_comb : t1 * X i + t2 * X i = X i := by
          calc t1 * X i + t2 * X i = (t1 + t2) * X i := by ring
            _ = 1 * X i := by rw [ht12]
            _ = X i := one_mul _
        linarith
      · refine ⟨0, by simp⟩
      · refine ⟨1, by simp [v]⟩
    have hP'_dist : dist I P' = r := by
      rw [dist_eq_norm, ← hP.1, dist_eq_norm]
      have h_eq_sq : ‖I - P'‖ ^ 2 = ‖I - P‖ ^ 2 := by
        have h1 : I - P' = -(P - I - c • v) := by simp only [P']; abel
        have h2 : I - P = -(P - I) := by abel
        rw [h1, h2, norm_neg, norm_neg, norm_sub_sq_real]
        rw [inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        have hc : c * ‖v‖ ^ 2 = 2 * inner ℝ (P - I) v := by
          dsimp only [c]
          field_simp [hv_sq_pos.ne']
        calc ‖P - I‖ ^ 2 - 2 * (c * inner ℝ (P - I) v) + c ^ 2 * ‖v‖ ^ 2
            = ‖P - I‖ ^ 2 - 2 * (c * inner ℝ (P - I) v) + c * (c * ‖v‖ ^ 2) := by ring
          _ = ‖P - I‖ ^ 2 := by rw [hc]; ring
      nlinarith [norm_nonneg (I - P'), norm_nonneg (I - P)]
    have hP'_eq : P' = P := huniq.unique ⟨hP'_dist, hP'_col⟩ hP
    have hcv0 : c • v = 0 := by
      ext i
      have hi := congr_arg (fun w : EuclideanSpace ℝ (Fin 2) => w i) hP'_eq
      simp only [P', PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul] at hi ⊢
      linarith
    have hc0 : c = 0 := (smul_eq_zero.mp hcv0).resolve_right hv_ne
    dsimp only [c] at hc0
    have h2 : 2 * inner ℝ (P - I) v = 0 := (div_eq_zero_iff.mp hc0).resolve_right hv_sq_pos.ne'
    linarith
  obtain ⟨t1, t2, ht12, hP_eq⟩ := col_pair_of_collinear P X Y hXY hP.2
  have h_det_eq : det2 (X - I) (Y - I) = det2 (P - I) (Y - X) := by
    have hPI : P - I = t1 • (X - I) + t2 • (Y - I) := by
      ext i
      have hPi := congr_arg (fun w : EuclideanSpace ℝ (Fin 2) => w i) hP_eq
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hPi ⊢
      have hI_comb : t1 * I i + t2 * I i = I i := by
        calc t1 * I i + t2 * I i = (t1 + t2) * I i := by ring
          _ = 1 * I i := by rw [ht12]
          _ = I i := one_mul _
      linarith
    simp only [det2, hPI, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    symm
    calc (t1 * (X 0 - I 0) + t2 * (Y 0 - I 0)) * (Y 1 - X 1) -
          (t1 * (X 1 - I 1) + t2 * (Y 1 - I 1)) * (Y 0 - X 0)
        = (t1 + t2) * ((X 0 - I 0) * (Y 1 - I 1) - (X 1 - I 1) * (Y 0 - I 0)) := by ring
      _ = 1 * ((X 0 - I 0) * (Y 1 - I 1) - (X 1 - I 1) * (Y 0 - I 0)) := by rw [ht12]
      _ = (X 0 - I 0) * (Y 1 - I 1) - (X 1 - I 1) * (Y 0 - I 0) := one_mul _
  have h_sq : det2 (P - I) (Y - X) ^ 2 = (r * dist X Y) ^ 2 := by
    have h_id : det2 (P - I) (Y - X) ^ 2 + inner ℝ (P - I) (Y - X) ^ 2 =
        ‖P - I‖ ^ 2 * ‖Y - X‖ ^ 2 := by
      simp only [det2, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
        Fin.sum_univ_two, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
      ring
    rw [h_orth] at h_id
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at h_id
    have hPI_norm : ‖P - I‖ = r := by rw [← dist_eq_norm, dist_comm, hP.1]
    have hYX_norm : ‖Y - X‖ = dist X Y := by rw [← dist_eq_norm, dist_comm]
    rw [hPI_norm, hYX_norm] at h_id
    rw [h_id]
    ring
  rw [h_det_eq]
  have h1 : |det2 (P - I) (Y - X)| = |r * dist X Y| := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq_eq_abs, h_sq]
  rwa [abs_of_nonneg (mul_nonneg hr0 dist_nonneg)] at h1

/-- Unit 34: PutnamBench.putnam_1966_a2 (Putnam 1966 A2). Prove exactly this statement; do not change it. -/
theorem proof (r : ℝ)
(A B C : EuclideanSpace ℝ (Fin 2))
(hABC : ¬Collinear ℝ {A, B, C})
(a b c p : ℝ)
(ha : a = dist B C)
(hb : b = dist C A)
(hc : c = dist A B)
(hp : p = (dist B C + dist C A + dist A B)/2)
(hr : ∃ I : EuclideanSpace ℝ (Fin 2),
(∃! P : EuclideanSpace ℝ (Fin 2), dist I P = r ∧ Collinear ℝ {P, B, C}) ∧
(∃! Q : EuclideanSpace ℝ (Fin 2), dist I Q = r ∧ Collinear ℝ {Q, C, A}) ∧
(∃! R : EuclideanSpace ℝ (Fin 2), dist I R = r ∧ Collinear ℝ {R, A, B}) ∧
(∀ Z : EuclideanSpace ℝ (Fin 2), dist I Z ≤ r → Z ∈ convexHull ℝ {A, B, C}))
: 1/(p - a)^2 + 1/(p - b)^2 + 1/(p - c)^2 ≥ 1/r^2 := by
  have hAB : A ≠ B := fun h => hABC (by rw [h]; simpa using collinear_pair ℝ B C)
  have hBC : B ≠ C := fun h => hABC (by rw [h]; simpa using collinear_pair ℝ A C)
  have hCA : C ≠ A := fun h => hABC (by rw [h]; simpa using collinear_pair ℝ B A)
  rcases hr with ⟨I, hP_uniq, hQ_uniq, hR_uniq, h_conv⟩
  rcases hP_uniq.exists with ⟨P, hP⟩
  rcases hQ_uniq.exists with ⟨Q, hQ⟩
  rcases hR_uniq.exists with ⟨R, hR⟩
  have hr0 : 0 ≤ r := hP.1 ▸ dist_nonneg
  have hr_pos : 0 < r := by
    rcases eq_or_lt_of_le hr0 with rfl | h
    · exfalso
      have hPI : P = I := (dist_eq_zero.mp hP.1).symm
      have hQI : Q = I := (dist_eq_zero.mp hQ.1).symm
      have hRI : R = I := (dist_eq_zero.mp hR.1).symm
      have hIBC : Collinear ℝ {I, B, C} := hPI ▸ hP.2
      have hICA : Collinear ℝ {I, C, A} := hQI ▸ hQ.2
      have hIAB : Collinear ℝ {I, A, B} := hRI ▸ hR.2
      by_cases hIC : I = C
      · subst hIC
        apply hABC
        have h_set : ({A, B, I} : Set (EuclideanSpace ℝ (Fin 2))) = {I, A, B} := by
          ext Z; simp [or_comm, or_left_comm]
        rwa [h_set]
      · obtain ⟨t1, t2, ht12, hB_eq⟩ := col_pair_of_collinear B I C hIC (by
          have h_set : ({B, I, C} : Set (EuclideanSpace ℝ (Fin 2))) = {I, B, C} := by
            ext Z; simp [or_comm, or_left_comm]
          rwa [h_set])
        obtain ⟨s1, s2, hs12, hA_eq⟩ := col_pair_of_collinear A I C hIC (by
          have h_set : ({A, I, C} : Set (EuclideanSpace ℝ (Fin 2))) = {I, C, A} := by
            ext Z; simp [or_comm, or_left_comm]
          rwa [h_set])
        apply hABC
        rw [collinear_iff_exists_forall_eq_smul_vadd]
        refine ⟨I, C - I, fun Z hZ => ?_⟩
        rcases hZ with rfl | rfl | rfl
        · refine ⟨s2, ?_⟩
          simp only [vadd_eq_add]
          ext i
          have hAi := congr_arg (fun w : EuclideanSpace ℝ (Fin 2) => w i) hA_eq
          simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hAi ⊢
          have hI_comb : s1 * I i + s2 * I i = I i := by
            calc s1 * I i + s2 * I i = (s1 + s2) * I i := by ring
              _ = 1 * I i := by rw [hs12]
              _ = I i := one_mul _
          linarith
        · refine ⟨t2, ?_⟩
          simp only [vadd_eq_add]
          ext i
          have hBi := congr_arg (fun w : EuclideanSpace ℝ (Fin 2) => w i) hB_eq
          simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hBi ⊢
          have hI_comb : t1 * I i + t2 * I i = I i := by
            calc t1 * I i + t2 * I i = (t1 + t2) * I i := by ring
              _ = 1 * I i := by rw [ht12]
              _ = I i := one_mul _
          linarith
        · refine ⟨1, by simp⟩
    · exact h
  have hI_conv : I ∈ convexHull ℝ ({A, B, C} : Finset (EuclideanSpace ℝ (Fin 2))) := by
    simpa [Finset.coe_insert, Finset.coe_singleton] using h_conv I (by simp [hr0])
  have hI_comb : ∃ tA tB tC : ℝ, 0 ≤ tA ∧ 0 ≤ tB ∧ 0 ≤ tC ∧ tA + tB + tC = 1 ∧
      I = tA • A + tB • B + tC • C := by
    rw [Finset.convexHull_eq] at hI_conv
    rcases hI_conv with ⟨w, hw0, hw1, hcm⟩
    refine ⟨w A, w B, w C, hw0 A (by simp), hw0 B (by simp), hw0 C (by simp), ?_, ?_⟩
    · have hsum : ∑ y ∈ ({A, B, C} : Finset _), w y = w A + w B + w C := by
        rw [Finset.sum_insert (by simp [hAB, hCA.symm]), Finset.sum_insert (by simp [hBC]),
          Finset.sum_singleton]
        ring
      linarith
    · rw [← hcm, Finset.centerMass_eq_of_sum_1 _ id hw1]
      simp only [id_eq]
      rw [Finset.sum_insert (by simp [hAB, hCA.symm]), Finset.sum_insert (by simp [hBC]),
        Finset.sum_singleton]
      abel
  rcases hI_comb with ⟨tA, tB, tC, htA, htB, htC, ht_sum, hI_eq⟩
  have h_det_BC : det2 (B - I) (C - I) = tA * det2 (B - A) (C - A) := by
    simp only [det2, hI_eq, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hB0 : B 0 - (tA * A 0 + tB * B 0 + tC * C 0) = tA * (B 0 - A 0) + tC * (B 0 - C 0) := by
      calc B 0 - (tA * A 0 + tB * B 0 + tC * C 0)
          = (tA + tB + tC) * B 0 - (tA * A 0 + tB * B 0 + tC * C 0) := by rw [ht_sum, one_mul]
        _ = tA * (B 0 - A 0) + tC * (B 0 - C 0) := by ring
    have hB1 : B 1 - (tA * A 1 + tB * B 1 + tC * C 1) = tA * (B 1 - A 1) + tC * (B 1 - C 1) := by
      calc B 1 - (tA * A 1 + tB * B 1 + tC * C 1)
          = (tA + tB + tC) * B 1 - (tA * A 1 + tB * B 1 + tC * C 1) := by rw [ht_sum, one_mul]
        _ = tA * (B 1 - A 1) + tC * (B 1 - C 1) := by ring
    have hC0 : C 0 - (tA * A 0 + tB * B 0 + tC * C 0) = tA * (C 0 - A 0) - tB * (B 0 - C 0) := by
      calc C 0 - (tA * A 0 + tB * B 0 + tC * C 0)
          = (tA + tB + tC) * C 0 - (tA * A 0 + tB * B 0 + tC * C 0) := by rw [ht_sum, one_mul]
        _ = tA * (C 0 - A 0) - tB * (B 0 - C 0) := by ring
    have hC1 : C 1 - (tA * A 1 + tB * B 1 + tC * C 1) = tA * (C 1 - A 1) - tB * (B 1 - C 1) := by
      calc C 1 - (tA * A 1 + tB * B 1 + tC * C 1)
          = (tA + tB + tC) * C 1 - (tA * A 1 + tB * B 1 + tC * C 1) := by rw [ht_sum, one_mul]
        _ = tA * (C 1 - A 1) - tB * (B 1 - C 1) := by ring
    rw [hB0, hB1, hC0, hC1]
    calc (tA * (B 0 - A 0) + tC * (B 0 - C 0)) * (tA * (C 1 - A 1) - tB * (B 1 - C 1)) -
          (tA * (B 1 - A 1) + tC * (B 1 - C 1)) * (tA * (C 0 - A 0) - tB * (B 0 - C 0))
        = tA * (tA + tB + tC) * ((B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0)) := by ring
      _ = tA * 1 * ((B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0)) := by rw [ht_sum]
      _ = tA * ((B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0)) := by ring
  have h_det_CA : det2 (C - I) (A - I) = tB * det2 (B - A) (C - A) := by
    simp only [det2, hI_eq, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have h1 : ∀ i : Fin 2, C i - (tA * A i + tB * B i + tC * C i) =
        (tA + tB + tC) * C i - (tA * A i + tB * B i + tC * C i) := fun i => by rw [ht_sum, one_mul]
    have h2 : ∀ i : Fin 2, A i - (tA * A i + tB * B i + tC * C i) =
        (tA + tB + tC) * A i - (tA * A i + tB * B i + tC * C i) := fun i => by rw [ht_sum, one_mul]
    rw [h1 0, h1 1, h2 0, h2 1]
    calc ((tA + tB + tC) * C 0 - (tA * A 0 + tB * B 0 + tC * C 0)) *
            ((tA + tB + tC) * A 1 - (tA * A 1 + tB * B 1 + tC * C 1)) -
          ((tA + tB + tC) * C 1 - (tA * A 1 + tB * B 1 + tC * C 1)) *
            ((tA + tB + tC) * A 0 - (tA * A 0 + tB * B 0 + tC * C 0))
        = tB * (tA + tB + tC) * ((B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0)) := by ring
      _ = tB * 1 * ((B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0)) := by rw [ht_sum]
      _ = tB * ((B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0)) := by ring
  have h_det_AB : det2 (A - I) (B - I) = tC * det2 (B - A) (C - A) := by
    simp only [det2, hI_eq, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have h1 : ∀ i : Fin 2, A i - (tA * A i + tB * B i + tC * C i) =
        (tA + tB + tC) * A i - (tA * A i + tB * B i + tC * C i) := fun i => by rw [ht_sum, one_mul]
    have h2 : ∀ i : Fin 2, B i - (tA * A i + tB * B i + tC * C i) =
        (tA + tB + tC) * B i - (tA * A i + tB * B i + tC * C i) := fun i => by rw [ht_sum, one_mul]
    rw [h1 0, h1 1, h2 0, h2 1]
    calc ((tA + tB + tC) * A 0 - (tA * A 0 + tB * B 0 + tC * C 0)) *
            ((tA + tB + tC) * B 1 - (tA * A 1 + tB * B 1 + tC * C 1)) -
          ((tA + tB + tC) * A 1 - (tA * A 1 + tB * B 1 + tC * C 1)) *
            ((tA + tB + tC) * B 0 - (tA * A 0 + tB * B 0 + tC * C 0))
        = tC * (tA + tB + tC) * ((B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0)) := by ring
      _ = tC * 1 * ((B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0)) := by rw [ht_sum]
      _ = tC * ((B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0)) := by ring
  have h_area_BC : |det2 (B - I) (C - I)| = r * a := by
    rw [ha]; exact det2_tangent I P B C r hBC hP_uniq hP
  have h_area_CA : |det2 (C - I) (A - I)| = r * b := by
    rw [hb]; exact det2_tangent I Q C A r hCA hQ_uniq hQ
  have h_area_AB : |det2 (A - I) (B - I)| = r * c := by
    rw [hc]; exact det2_tangent I R A B r hAB hR_uniq hR
  have h_det_sum : r * (a + b + c) = |det2 (B - A) (C - A)| := by
    have h1 : |tA * det2 (B - A) (C - A)| = tA * |det2 (B - A) (C - A)| := by
      rw [abs_mul, abs_of_nonneg htA]
    have h2 : |tB * det2 (B - A) (C - A)| = tB * |det2 (B - A) (C - A)| := by
      rw [abs_mul, abs_of_nonneg htB]
    have h3 : |tC * det2 (B - A) (C - A)| = tC * |det2 (B - A) (C - A)| := by
      rw [abs_mul, abs_of_nonneg htC]
    rw [h_det_BC, h1] at h_area_BC
    rw [h_det_CA, h2] at h_area_CA
    rw [h_det_AB, h3] at h_area_AB
    calc r * (a + b + c) = r * a + r * b + r * c := by ring
      _ = (tA + tB + tC) * |det2 (B - A) (C - A)| := by linarith
      _ = 1 * |det2 (B - A) (C - A)| := by rw [ht_sum]
      _ = |det2 (B - A) (C - A)| := one_mul _
  have h_heron : det2 (B - A) (C - A) ^ 2 = 4 * p * (p - a) * (p - b) * (p - c) := by
    have ha2 : a ^ 2 = (B 0 - C 0) ^ 2 + (B 1 - C 1) ^ 2 := by
      rw [ha, dist_eq_norm, EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    have hb2 : b ^ 2 = (C 0 - A 0) ^ 2 + (C 1 - A 1) ^ 2 := by
      rw [hb, dist_eq_norm, EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    have hc2 : c ^ 2 = (A 0 - B 0) ^ 2 + (A 1 - B 1) ^ 2 := by
      rw [hc, dist_eq_norm, EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    have hp_eq : p = (a + b + c) / 2 := by rw [hp, ha, hb, hc]
    have h_alg : 16 * (p * (p - a) * (p - b) * (p - c)) =
        2 * (a ^ 2 * b ^ 2 + b ^ 2 * c ^ 2 + c ^ 2 * a ^ 2) - (a ^ 4 + b ^ 4 + c ^ 4) := by
      rw [hp_eq]; ring
    have h_det_alg : 4 * det2 (B - A) (C - A) ^ 2 =
        2 * (a ^ 2 * b ^ 2 + b ^ 2 * c ^ 2 + c ^ 2 * a ^ 2) - (a ^ 4 + b ^ 4 + c ^ 4) := by
      simp only [det2, PiLp.sub_apply]
      rw [show a ^ 4 = (a ^ 2) ^ 2 by ring, show b ^ 4 = (b ^ 2) ^ 2 by ring,
        show c ^ 4 = (c ^ 2) ^ 2 by ring, ha2, hb2, hc2]
      ring
    linarith
  have h_r_heron : r ^ 2 * p = (p - a) * (p - b) * (p - c) := by
    have hp_eq : 2 * p = a + b + c := by rw [hp, ha, hb, hc]; ring
    have h1 : (2 * r * p) ^ 2 = det2 (B - A) (C - A) ^ 2 := by
      rw [show 2 * r * p = r * (2 * p) by ring, hp_eq, h_det_sum, sq_abs]
    have hp_pos : 0 < p := by
      have ha_pos : 0 < a := ha ▸ dist_pos.mpr hBC
      have hb_pos : 0 < b := hb ▸ dist_pos.mpr hCA
      have hc_pos : 0 < c := hc ▸ dist_pos.mpr hAB
      linarith
    have h2 : 4 * p * (r ^ 2 * p) = 4 * p * ((p - a) * (p - b) * (p - c)) := by
      linarith [h_heron, h1]
    exact mul_left_cancel₀ (by linarith : (4 * p) ≠ 0) h2
  have hpa_nn : 0 ≤ p - a := by
    have := dist_triangle B A C
    rw [hp, ha]; linarith [dist_comm A B, dist_comm A C]
  have hpb_nn : 0 ≤ p - b := by
    have := dist_triangle C B A
    rw [hp, hb]; linarith [dist_comm B C, dist_comm A B]
  have hpc_nn : 0 ≤ p - c := by
    have := dist_triangle A C B
    rw [hp, hc]; linarith [dist_comm C A, dist_comm C B]
  have hp_pos : 0 < p := by
    have ha_pos : 0 < a := ha ▸ dist_pos.mpr hBC
    linarith
  have hprod_pos : 0 < (p - a) * (p - b) * (p - c) := by
    rw [← h_r_heron]
    positivity
  have hpa_pos : 0 < p - a := by
    rcases eq_or_lt_of_le hpa_nn with h0 | hpos
    · rw [← h0] at hprod_pos; simp at hprod_pos
    · exact hpos
  have hpb_pos : 0 < p - b := by
    rcases eq_or_lt_of_le hpb_nn with h0 | hpos
    · rw [← h0] at hprod_pos; simp at hprod_pos
    · exact hpos
  have hpc_pos : 0 < p - c := by
    rcases eq_or_lt_of_le hpc_nn with h0 | hpos
    · rw [← h0] at hprod_pos; simp at hprod_pos
    · exact hpos
  set x := p - a
  set y := p - b
  set z := p - c
  have hxyz : x + y + z = p := by
    dsimp only [x, y, z]
    rw [hp, ha, hb, hc]
    ring
  have h_inv_r : 1 / r ^ 2 = 1 / (y * z) + 1 / (z * x) + 1 / (x * y) := by
    have h1 : r ^ 2 * (x + y + z) = x * y * z := by rw [hxyz, h_r_heron]
    field_simp [hr_pos.ne', hpa_pos.ne', hpb_pos.ne', hpc_pos.ne']
    linarith
  have h_sq_ineq : 0 ≤ (1 / x - 1 / y) ^ 2 + (1 / y - 1 / z) ^ 2 + (1 / z - 1 / x) ^ 2 := by
    positivity
  have h_alg_ineq : 1 / x ^ 2 + 1 / y ^ 2 + 1 / z ^ 2 -
      (1 / (y * z) + 1 / (z * x) + 1 / (x * y)) =
      ((1 / x - 1 / y) ^ 2 + (1 / y - 1 / z) ^ 2 + (1 / z - 1 / x) ^ 2) / 2 := by
    field_simp [hpa_pos.ne', hpb_pos.ne', hpc_pos.ne']
    ring
  linarith [h_inv_r, h_sq_ineq, h_alg_ineq]

end Thsis.Unit34

