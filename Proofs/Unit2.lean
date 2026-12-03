import Statements.PutnamBench.Putnam1962A3

open MeasureTheory
open PutnamBench

namespace Thsis.Unit2

private lemma lin_indep_of_not_collinear {A B C : EuclideanSpace ℝ (Fin 2)}
    (hABC : ¬Collinear ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2)))) :
    ∀ x y : ℝ, x • (B - A) + y • (C - A) = 0 → x = 0 ∧ y = 0 := by
  intro x y hxy
  by_contra h
  push Not at h
  apply hABC
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  by_cases hx : x ≠ 0
  · refine ⟨A, C - A, ?_⟩
    rintro p (hp | hp | hp)
    · exact ⟨0, by rw [hp]; simp⟩
    · refine ⟨-(y / x), ?_⟩
      have h1 : B - A = (-(y / x)) • (C - A) := by
        have h2 : x • (B - A) = (-y) • (C - A) := by
          rw [neg_smul]
          exact eq_neg_of_add_eq_zero_left hxy
        have h3 := congrArg (fun v => x⁻¹ • v) h2
        simp only [smul_smul, inv_mul_cancel₀ hx, one_smul] at h3
        rw [h3]
        congr 1
        ring
      rw [hp, ← h1, vadd_eq_add, sub_add_cancel]
    · exact ⟨1, by rw [hp]; simp⟩
  · push Not at hx
    have hy : y ≠ 0 := h hx
    refine ⟨A, B - A, ?_⟩
    rintro p (hp | hp | hp)
    · exact ⟨0, by rw [hp]; simp⟩
    · exact ⟨1, by rw [hp]; simp⟩
    · rw [hx, zero_smul, zero_add] at hxy
      have hCA : C - A = 0 := (smul_eq_zero.mp hxy).resolve_left hy
      refine ⟨0, ?_⟩
      rw [hp, zero_smul, zero_vadd]
      exact sub_eq_zero.mp hCA

private lemma segment_ratio_eq {X Y Z : EuclideanSpace ℝ (Fin 2)} {k : ℝ}
    (hk : 0 < k) (hYZ : Y ≠ Z)
    (hseg : X ∈ segment ℝ Y Z) (hratio : dist Z X / dist X Y = k) :
    X = (k / (k + 1)) • Y + (1 / (k + 1)) • Z := by
  rcases hseg with ⟨a, b, ha, hb, hab, rfl⟩
  have h1 : Z - (a • Y + b • Z) = a • (Z - Y) := by
    have hb' : b = 1 - a := by linarith
    rw [hb']
    module
  have h2 : (a • Y + b • Z) - Y = b • (Z - Y) := by
    have ha' : a = 1 - b := by linarith
    rw [ha']
    module
  have hd1 : dist Z (a • Y + b • Z) = a * ‖Z - Y‖ := by
    rw [dist_eq_norm, h1, norm_smul, Real.norm_of_nonneg ha]
  have hd2 : dist (a • Y + b • Z) Y = b * ‖Z - Y‖ := by
    rw [dist_eq_norm, h2, norm_smul, Real.norm_of_nonneg hb]
  have hnorm : ‖Z - Y‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hYZ.symm)
  rw [hd1, hd2, mul_div_mul_right _ _ hnorm] at hratio
  have hb_ne : b ≠ 0 := by
    intro hb0
    rw [hb0, div_zero] at hratio
    linarith
  have ha_eq : a = k * b := (div_eq_iff hb_ne).mp hratio
  have hk1 : k + 1 ≠ 0 := by linarith
  have hb_val : b = 1 / (k + 1) := by
    have : (k + 1) * b = 1 := by linarith
    field_simp
    linarith
  have ha_val : a = k / (k + 1) := by
    rw [ha_eq, hb_val]
    ring
  rw [ha_val, hb_val]

private lemma cevian_inter {A B C B' C' P : EuclideanSpace ℝ (Fin 2)} {k : ℝ}
    (hk : 0 < k)
    (hlin : ∀ x y : ℝ, x • (B - A) + y • (C - A) = 0 → x = 0 ∧ y = 0)
    (hB' : B' = (k / (k + 1)) • C + (1 / (k + 1)) • A)
    (hC' : C' = (k / (k + 1)) • A + (1 / (k + 1)) • B)
    (hPB : P ∈ segment ℝ B B') (hPC : P ∈ segment ℝ C C') :
    P - A = (1 / (k^2 + k + 1)) • (B - A) + (k^2 / (k^2 + k + 1)) • (C - A) := by
  rcases hPB with ⟨u₁, v₁, -, -, huv₁, hP₁⟩
  rcases hPC with ⟨u₂, v₂, -, -, huv₂, hP₂⟩
  have hk1 : k + 1 ≠ 0 := by linarith
  have hD : k^2 + k + 1 ≠ 0 := by nlinarith
  have h1 : P - A = u₁ • (B - A) + (v₁ * (k / (k + 1))) • (C - A) := by
    rw [← hP₁, hB']
    have hv₁ : v₁ = 1 - u₁ := by linarith
    rw [hv₁]
    have hsub : u₁ • B + (1 - u₁) • ((k / (k + 1)) • C + (1 / (k + 1)) • A) - A =
        u₁ • (B - A) + ((1 - u₁) * (k / (k + 1))) • (C - A) +
          ((u₁ + (1 - u₁) * (k / (k + 1)) + (1 - u₁) * (1 / (k + 1)) - 1) • A) := by
      rw [smul_add, smul_smul, smul_smul]
      module
    rw [hsub]
    have hzero : u₁ + (1 - u₁) * (k / (k + 1)) + (1 - u₁) * (1 / (k + 1)) - 1 = 0 := by
      field_simp; ring
    rw [hzero, zero_smul, add_zero]
  have h2 : P - A = (v₂ * (1 / (k + 1))) • (B - A) + u₂ • (C - A) := by
    rw [← hP₂, hC']
    have hv₂ : v₂ = 1 - u₂ := by linarith
    rw [hv₂]
    have hsub : u₂ • C + (1 - u₂) • ((k / (k + 1)) • A + (1 / (k + 1)) • B) - A =
        ((1 - u₂) * (1 / (k + 1))) • (B - A) + u₂ • (C - A) +
          ((u₂ + (1 - u₂) * (k / (k + 1)) + (1 - u₂) * (1 / (k + 1)) - 1) • A) := by
      rw [smul_add, smul_smul, smul_smul]
      module
    rw [hsub]
    have hzero : u₂ + (1 - u₂) * (k / (k + 1)) + (1 - u₂) * (1 / (k + 1)) - 1 = 0 := by
      field_simp; ring
    rw [hzero, zero_smul, add_zero]
  have hdiff : (u₁ - v₂ * (1 / (k + 1))) • (B - A) + (v₁ * (k / (k + 1)) - u₂) • (C - A) = 0 := by
    have := sub_eq_zero.mpr (h1.symm.trans h2)
    rw [← this]
    module
  obtain ⟨heq1, heq2⟩ := hlin _ _ hdiff
  have hu1 : u₁ = 1 / (k^2 + k + 1) := by
    have h1' : u₁ = v₂ / (k + 1) := by linear_combination heq1
    have h2' : u₂ = v₁ * k / (k + 1) := by linear_combination -heq2
    have : u₁ * (k^2 + k + 1) = 1 := by
      have h3 : (k + 1) * u₁ = v₂ := by
        rw [h1']; field_simp
      have h4 : (k + 1) * u₂ = v₁ * k := by
        rw [h2']; field_simp
      nlinarith
    field_simp
    linarith
  have hv1k : v₁ * (k / (k + 1)) = k^2 / (k^2 + k + 1) := by
    have hv1_eq : v₁ = (k^2 + k) / (k^2 + k + 1) := by
      have : v₁ = 1 - u₁ := by linarith
      rw [this, hu1]
      field_simp
      ring
    rw [hv1_eq]
    field_simp
  rw [h1, hu1, hv1k]

private lemma volume_triangle_pos_and_lt_top {v₁ v₂ : EuclideanSpace ℝ (Fin 2)}
    (hlin : ∀ x y : ℝ, x • v₁ + y • v₂ = 0 → x = 0 ∧ y = 0) :
    volume (convexHull ℝ ({0, v₁, v₂} : Set (EuclideanSpace ℝ (Fin 2)))) ≠ 0 ∧
    volume (convexHull ℝ ({0, v₁, v₂} : Set (EuclideanSpace ℝ (Fin 2)))) ≠ ⊤ := by
  let S₀ : Set (EuclideanSpace ℝ (Fin 2)) := convexHull ℝ ({0, v₁, v₂} : Set _)
  have hlt_top : volume S₀ ≠ ⊤ := by
    have hfin : ({0, v₁, v₂} : Set (EuclideanSpace ℝ (Fin 2))).Finite := by simp
    exact (hfin.isCompact_convexHull (𝕜 := ℝ)).measure_lt_top.ne
  -- Build invertible linear map E : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)
  -- sending e₀ ↦ v₁, e₁ ↦ v₂
  let E : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (EuclideanSpace.proj (0 : Fin 2)).toLinearMap.smulRight v₁ +
      (EuclideanSpace.proj (1 : Fin 2)).toLinearMap.smulRight v₂
  have hE_apply : ∀ z : EuclideanSpace ℝ (Fin 2), E z = z 0 • v₁ + z 1 • v₂ := by
    intro z; rfl
  have hE_inj : Function.Injective E := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    rw [hE_apply] at hz
    obtain ⟨h0, h1⟩ := hlin (z 0) (z 1) hz
    ext i
    fin_cases i
    · exact h0
    · exact h1
  have hE_det : E.det ≠ 0 := by
    let eE := LinearEquiv.ofInjectiveEndo E hE_inj
    intro hdet
    have h1 : (eE.symm.toLinearMap.comp E).det = 1 := by
      have hcomp : eE.symm.toLinearMap.comp E = LinearMap.id := by
        apply LinearMap.ext; intro z; exact eE.symm_apply_apply z
      rw [hcomp, LinearMap.det_id]
    rw [LinearMap.det_comp, hdet, mul_zero] at h1
    exact zero_ne_one h1
  -- The open box U = {z | 0 < z 0 ∧ z 0 < 1/2 ∧ 0 < z 1 ∧ z 1 < 1/2} maps into S₀
  let U : Set (EuclideanSpace ℝ (Fin 2)) :=
    {z | 0 < z 0 ∧ z 0 < 1 / 2 ∧ 0 < z 1 ∧ z 1 < 1 / 2}
  have hU_open : IsOpen U := by
    have h0 : Continuous (fun z : EuclideanSpace ℝ (Fin 2) => z 0) :=
      (EuclideanSpace.proj (0 : Fin 2)).continuous
    have h1 : Continuous (fun z : EuclideanSpace ℝ (Fin 2) => z 1) :=
      (EuclideanSpace.proj (1 : Fin 2)).continuous
    exact (isOpen_lt continuous_const h0).inter
      ((isOpen_lt h0 continuous_const).inter
        ((isOpen_lt continuous_const h1).inter (isOpen_lt h1 continuous_const)))
  have hU_ne : U.Nonempty := by
    refine ⟨WithLp.equiv 2 (Fin 2 → ℝ) |>.symm (fun _ => (1 / 4 : ℝ)), ?_⟩
    simp [U]; norm_num
  have hU_pos : 0 < volume U := hU_open.measure_pos volume hU_ne
  have hEU_sub : E '' U ⊆ S₀ := by
    rintro _ ⟨z, ⟨hz0, hz0', hz1, hz1'⟩, rfl⟩
    rw [hE_apply]
    have hconv : Convex ℝ S₀ := convex_convexHull ℝ _
    have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ S₀ := subset_convexHull ℝ _ (by simp)
    have h1_mem : v₁ ∈ S₀ := subset_convexHull ℝ _ (by simp)
    have h2_mem : v₂ ∈ S₀ := subset_convexHull ℝ _ (by simp)
    have hw0 : 0 ≤ 1 - z 0 - z 1 := by linarith
    have hsum : (1 - z 0 - z 1) + z 0 + z 1 = 1 := by ring
    have hcombo : z 0 • v₁ + z 1 • v₂ =
        (1 - z 0 - z 1) • (0 : EuclideanSpace ℝ (Fin 2)) + z 0 • v₁ + z 1 • v₂ := by simp
    rw [hcombo]
    have h12 : (z 0 / (z 0 + z 1)) • v₁ + (z 1 / (z 0 + z 1)) • v₂ ∈ S₀ := by
      have hpos : 0 < z 0 + z 1 := by linarith
      refine hconv h1_mem h2_mem (by positivity) (by positivity) ?_
      field_simp
    have hfinal : (1 - z 0 - z 1) • (0 : EuclideanSpace ℝ (Fin 2)) +
        (z 0 + z 1) • ((z 0 / (z 0 + z 1)) • v₁ + (z 1 / (z 0 + z 1)) • v₂) ∈ S₀ := by
      exact hconv h0_mem h12 hw0 (by linarith) (by ring)
    have heq : (1 - z 0 - z 1) • (0 : EuclideanSpace ℝ (Fin 2)) +
        (z 0 + z 1) • ((z 0 / (z 0 + z 1)) • v₁ + (z 1 / (z 0 + z 1)) • v₂) =
        (1 - z 0 - z 1) • (0 : EuclideanSpace ℝ (Fin 2)) + z 0 • v₁ + z 1 • v₂ := by
      have hne : z 0 + z 1 ≠ 0 := by linarith
      rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hne, mul_div_cancel₀ _ hne]
      abel
    rwa [← heq]
  have hEU_pos : 0 < volume (E '' U) := by
    rw [Measure.addHaar_image_linearMap]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (abs_pos.mpr hE_det)).ne' hU_pos.ne'
  have hS₀_ne : volume S₀ ≠ 0 :=
    (lt_of_lt_of_le hEU_pos (measure_mono hEU_sub)).ne'
  exact ⟨hS₀_ne, hlt_top⟩

/-- Unit 2: PutnamBench.putnam_1962_a3 (Putnam 1962 A3). Prove exactly this statement; do not change it. -/
theorem proof (A B C A' B' C' P Q R : EuclideanSpace ℝ (Fin 2))
(k : ℝ)
(hk : k > 0)
(hABC : ¬Collinear ℝ {A, B, C})
(hA' : A' ∈ segment ℝ B C ∧ dist C A' / dist A' B = k)
(hB' : B' ∈ segment ℝ C A ∧ dist A B' / dist B' C = k)
(hC' : C' ∈ segment ℝ A B ∧ dist B C' / dist C' A = k)
(hP : P ∈ segment ℝ B B' ∧ P ∈ segment ℝ C C')
(hQ : Q ∈ segment ℝ C C' ∧ Q ∈ segment ℝ A A')
(hR : R ∈ segment ℝ A A' ∧ R ∈ segment ℝ B B')
: (volume (convexHull ℝ {P, Q, R})).toReal / (volume (convexHull ℝ {A, B, C})).toReal = (k - 1)^2 / (k^2 + k + 1) := by
  have hlin := lin_indep_of_not_collinear hABC
  have hAB : A ≠ B := by
    intro h
    have := hlin 1 0 (by rw [h, sub_self, smul_zero, zero_smul, add_zero])
    norm_num at this
  have hAC : A ≠ C := by
    intro h
    have := hlin 0 1 (by rw [h, sub_self, smul_zero, zero_smul, add_zero])
    norm_num at this
  have hBC : B ≠ C := by
    intro h
    have := hlin 1 (-1) (by rw [h]; module)
    norm_num at this
  have hA'_eq : A' = (k / (k + 1)) • B + (1 / (k + 1)) • C :=
    segment_ratio_eq hk hBC hA'.1 hA'.2
  have hB'_eq : B' = (k / (k + 1)) • C + (1 / (k + 1)) • A :=
    segment_ratio_eq hk hAC.symm hB'.1 hB'.2
  have hC'_eq : C' = (k / (k + 1)) • A + (1 / (k + 1)) • B :=
    segment_ratio_eq hk hAB hC'.1 hC'.2
  -- Compute P - A, Q - A, R - A in terms of v₁ = B - A, v₂ = C - A
  let v₁ : EuclideanSpace ℝ (Fin 2) := B - A
  let v₂ : EuclideanSpace ℝ (Fin 2) := C - A
  let D : ℝ := k^2 + k + 1
  have hD_pos : 0 < D := by dsimp [D]; nlinarith
  have hD_ne : D ≠ 0 := hD_pos.ne'
  have hP_eq : P - A = (1 / D) • v₁ + (k^2 / D) • v₂ :=
    cevian_inter hk hlin hB'_eq hC'_eq hP.1 hP.2
  have hlin_BCA : ∀ x y : ℝ, x • (C - B) + y • (A - B) = 0 → x = 0 ∧ y = 0 := by
    intro x y hxy
    have hxy' : (-x - y) • v₁ + x • v₂ = 0 := by
      dsimp [v₁, v₂]; rw [← hxy]; module
    obtain ⟨h1, h2⟩ := hlin _ _ hxy'
    exact ⟨h2, by linarith⟩
  have hQ_B : Q - B = (1 / D) • (C - B) + (k^2 / D) • (A - B) :=
    cevian_inter hk hlin_BCA hC'_eq hA'_eq hQ.1 hQ.2
  have hQ_eq : Q - A = (k / D) • v₁ + (1 / D) • v₂ := by
    have hsub : Q - A = (Q - B) + v₁ := by dsimp [v₁]; abel
    rw [hsub, hQ_B]
    have hCB : C - B = v₂ - v₁ := by dsimp [v₁, v₂]; abel
    have hAB' : A - B = -v₁ := by dsimp [v₁]; abel
    rw [hCB, hAB']
    have hcoeff : 1 - 1 / D - k^2 / D = k / D := by
      dsimp [D]; field_simp; ring
    rw [← hcoeff]
    module
  have hlin_CAB : ∀ x y : ℝ, x • (A - C) + y • (B - C) = 0 → x = 0 ∧ y = 0 := by
    intro x y hxy
    have hxy' : y • v₁ + (-x - y) • v₂ = 0 := by
      dsimp [v₁, v₂]; rw [← hxy]; module
    obtain ⟨h1, h2⟩ := hlin _ _ hxy'
    exact ⟨by linarith, h1⟩
  have hR_C : R - C = (1 / D) • (A - C) + (k^2 / D) • (B - C) :=
    cevian_inter hk hlin_CAB hA'_eq hB'_eq hR.1 hR.2
  have hR_eq : R - A = (k^2 / D) • v₁ + (k / D) • v₂ := by
    have hsub : R - A = (R - C) + v₂ := by dsimp [v₂]; abel
    rw [hsub, hR_C]
    have hAC' : A - C = -v₂ := by dsimp [v₂]; abel
    have hBC' : B - C = v₁ - v₂ := by dsimp [v₁, v₂]; abel
    rw [hAC', hBC']
    have hcoeff : 1 - 1 / D - k^2 / D = k / D := by
      dsimp [D]; field_simp; ring
    rw [← hcoeff]
    module
  have hQP : Q - P = ((k - 1) / D) • v₁ + ((1 - k^2) / D) • v₂ := by
    have : Q - P = (Q - A) - (P - A) := by abel
    rw [this, hQ_eq, hP_eq]
    have h1 : k / D - 1 / D = (k - 1) / D := by ring
    have h2 : 1 / D - k^2 / D = (1 - k^2) / D := by ring
    rw [← h1, ← h2]
    module
  have hRP : R - P = ((k^2 - 1) / D) • v₁ + ((k - k^2) / D) • v₂ := by
    have : R - P = (R - A) - (P - A) := by abel
    rw [this, hR_eq, hP_eq]
    have h1 : k^2 / D - 1 / D = (k^2 - 1) / D := by ring
    have h2 : k / D - k^2 / D = (k - k^2) / D := by ring
    rw [← h1, ← h2]
    module
  -- Build basis b = ![v₁, v₂] of EuclideanSpace ℝ (Fin 2)
  have hli : LinearIndependent ℝ ![v₁, v₂] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hg' : g 0 • v₁ + g 1 • v₂ = 0 := by
      simpa [Fin.sum_univ_two] using hg
    obtain ⟨h0, h1⟩ := hlin (g 0) (g 1) hg'
    fin_cases i
    · exact h0
    · exact h1
  let b : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    basisOfLinearIndependentOfCardEqFinrank hli (by simp)
  have hb0 : b 0 = v₁ := by simp [b]
  have hb1 : b 1 = v₂ := by simp [b]
  -- Define linear map L sending v₁ ↦ Q - P, v₂ ↦ R - P
  let L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    b.constr ℝ ![Q - P, R - P]
  have hL0 : L v₁ = Q - P := by rw [← hb0]; simp [L]
  have hL1 : L v₂ = R - P := by rw [← hb1]; simp [L]
  -- Compute L.det via its matrix in basis b
  have hL_det : L.det = (k - 1)^2 / D := by
    rw [← LinearMap.det_toMatrix b L, Matrix.det_fin_two]
    have hm00 : LinearMap.toMatrix b b L 0 0 = (k - 1) / D := by
      rw [LinearMap.toMatrix_apply, hb0, hL0, hQP, ← hb0, ← hb1]
      simp
    have hm10 : LinearMap.toMatrix b b L 1 0 = (1 - k^2) / D := by
      rw [LinearMap.toMatrix_apply, hb0, hL0, hQP, ← hb0, ← hb1]
      simp
    have hm01 : LinearMap.toMatrix b b L 0 1 = (k^2 - 1) / D := by
      rw [LinearMap.toMatrix_apply, hb1, hL1, hRP, ← hb0, ← hb1]
      simp
    have hm11 : LinearMap.toMatrix b b L 1 1 = (k - k^2) / D := by
      rw [LinearMap.toMatrix_apply, hb1, hL1, hRP, ← hb0, ← hb1]
      simp
    rw [hm00, hm10, hm01, hm11]
    dsimp [D]
    field_simp
    ring
  -- Relate volumes via translation and L
  let S₀ : Set (EuclideanSpace ℝ (Fin 2)) := convexHull ℝ ({0, v₁, v₂} : Set _)
  have hvol_trans : ∀ (c : EuclideanSpace ℝ (Fin 2)) (s : Set (EuclideanSpace ℝ (Fin 2))),
      volume ((fun x => c + x) '' s) = volume s := by
    intro c s
    have hset : (fun x => c + x) '' s = (fun x => -c + x) ⁻¹' s := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        simpa [Set.mem_preimage] using hy
      · intro hx
        exact ⟨-c + x, hx, add_neg_cancel_left c x⟩
    rw [hset, measure_preimage_add]
  have hABC_eq : convexHull ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2))) =
      (fun x => A + x) '' S₀ := by
    let T : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (AffineEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin 2)) A).toAffineMap
    have hmap := AffineMap.image_convexHull T ({0, v₁, v₂} : Set (EuclideanSpace ℝ (Fin 2)))
    have hT : (⇑T) = (fun x => A + x) := by ext x; simp [T]
    rw [hT] at hmap
    rw [hmap]
    congr 1
    simp only [Set.image_insert_eq, Set.image_singleton, v₁, v₂, add_zero, add_sub_cancel]
  have hPQR_eq : convexHull ℝ ({P, Q, R} : Set (EuclideanSpace ℝ (Fin 2))) =
      (fun x => P + x) '' (L '' S₀) := by
    have h1 : L '' S₀ = convexHull ℝ ({0, Q - P, R - P} : Set (EuclideanSpace ℝ (Fin 2))) := by
      have hmap := AffineMap.image_convexHull L.toAffineMap ({0, v₁, v₂} : Set _)
      change ⇑L.toAffineMap '' convexHull ℝ ({0, v₁, v₂} : Set _) = _
      rw [hmap]
      congr 1
      ext x
      simp [hL0, hL1, eq_comm]
    rw [h1]
    let T : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (AffineEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin 2)) P).toAffineMap
    have hmap := AffineMap.image_convexHull T ({0, Q - P, R - P} : Set (EuclideanSpace ℝ (Fin 2)))
    have hT : (⇑T) = (fun x => P + x) := by ext x; simp [T]
    rw [hT] at hmap
    rw [hmap]
    congr 1
    simp only [Set.image_insert_eq, Set.image_singleton, add_zero, add_sub_cancel]
  have hvol_ABC : volume (convexHull ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2)))) =
      volume S₀ := by
    rw [hABC_eq, hvol_trans]
  have hvol_PQR : volume (convexHull ℝ ({P, Q, R} : Set (EuclideanSpace ℝ (Fin 2)))) =
      ENNReal.ofReal ((k - 1)^2 / D) * volume S₀ := by
    rw [hPQR_eq, hvol_trans, Measure.addHaar_image_linearMap, hL_det,
      abs_of_nonneg (by positivity)]
  obtain ⟨hS₀_ne0, hS₀_netop⟩ := volume_triangle_pos_and_lt_top hlin
  have htoReal_ne0 : (volume S₀).toReal ≠ 0 :=
    (ENNReal.toReal_pos hS₀_ne0 hS₀_netop).ne'
  rw [hvol_PQR, hvol_ABC, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    mul_div_cancel_right₀ _ htoReal_ne0]

end Thsis.Unit2
