import Statements.PutnamBench.Putnam1994A3

open Filter Topology
open PutnamBench

namespace Thsis.Unit175

private lemma mem_triangle {T : Set (EuclideanSpace ℝ (Fin 2))}
    (hT : T = convexHull ℝ {!₂[0, 0], !₂[1, 0], !₂[0, 1]})
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x + y ≤ 1) :
    !₂[x, y] ∈ T := by
  rw [hT]
  let a : ℝ := 1 - x - y
  have ha : 0 ≤ a := by linarith
  have hsum : a + x + y = 1 := by ring
  have hcomb : !₂[x, y] = a • !₂[0, 0] + x • !₂[1, 0] + y • !₂[0, 1] := by
    ext i
    fin_cases i <;> simp [a]
  rw [hcomb]
  have h_mem0 : (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) ∈
      convexHull ℝ ({!₂[0, 0], !₂[1, 0], !₂[0, 1]} : Set (EuclideanSpace ℝ (Fin 2))) :=
    subset_convexHull ℝ _ (by simp)
  have h_mem1 : (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) ∈
      convexHull ℝ ({!₂[0, 0], !₂[1, 0], !₂[0, 1]} : Set (EuclideanSpace ℝ (Fin 2))) :=
    subset_convexHull ℝ _ (by simp)
  have h_mem2 : (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) ∈
      convexHull ℝ ({!₂[0, 0], !₂[1, 0], !₂[0, 1]} : Set (EuclideanSpace ℝ (Fin 2))) :=
    subset_convexHull ℝ _ (by simp)
  have hconv := convex_convexHull ℝ ({!₂[0, 0], !₂[1, 0], !₂[0, 1]} : Set (EuclideanSpace ℝ (Fin 2)))
  by_cases h0 : a + x = 0
  · have ha0 : a = 0 := by linarith
    have hx0 : x = 0 := by linarith
    have hy1 : y = 1 := by linarith
    rw [ha0, hx0, hy1, zero_smul, zero_smul, add_zero, zero_add, one_smul]
    exact h_mem2
  · have hax_pos : 0 < a + x := lt_of_le_of_ne (by linarith) (Ne.symm h0)
    have h_mid : ((a / (a + x)) • (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) +
        (x / (a + x)) • (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))) ∈
        convexHull ℝ ({!₂[0, 0], !₂[1, 0], !₂[0, 1]} : Set (EuclideanSpace ℝ (Fin 2))) := by
      refine hconv h_mem0 h_mem1 (div_nonneg ha (le_of_lt hax_pos)) (div_nonneg hx (le_of_lt hax_pos)) ?_
      field_simp [h0]
    have h_full := hconv h_mid h_mem2 (le_of_lt hax_pos) hy (by linarith)
    have h_eq : (a + x) • ((a / (a + x)) • (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) +
        (x / (a + x)) • (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))) +
        y • (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) =
        a • !₂[0, 0] + x • !₂[1, 0] + y • !₂[0, 1] := by
      rw [smul_add, smul_smul, smul_smul]
      have h1 : (a + x) * (a / (a + x)) = a := by field_simp [h0]
      have h2 : (a + x) * (x / (a + x)) = x := by field_simp [h0]
      rw [h1, h2]
    rwa [← h_eq]

private lemma dist_sq_eucl2 (x₁ y₁ x₂ y₂ : ℝ) :
    dist (!₂[x₁, y₁] : EuclideanSpace ℝ (Fin 2)) !₂[x₂, y₂] ^ 2 =
    (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq]
  simp [Fin.sum_univ_two, Real.dist_eq, sq_abs]

private lemma dist_ge_of_sq_ge {p q : EuclideanSpace ℝ (Fin 2)} {d : ℝ} (_ : 0 ≤ d)
    (h : d ^ 2 ≤ dist p q ^ 2) : dist p q ≥ d := by
  nlinarith [dist_nonneg (x := p) (y := q)]

/-- Unit 175: PutnamBench.putnam_1994_a3 (Putnam 1994 A3). Prove exactly this statement; do not change it. -/
theorem proof (T : Set (EuclideanSpace ℝ (Fin 2)))
(hT : T = convexHull ℝ {!₂[0,0], !₂[1,0], !₂[0,1]})
(Tcolors : T → Fin 4)
: ∃ p q : T, Tcolors p = Tcolors q ∧ dist p.1 q.1 ≥ 2 - Real.sqrt 2 := by
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs2_gt1 : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs2_lt2 : Real.sqrt 2 < 2 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by norm_num]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  let d : ℝ := 2 - Real.sqrt 2
  have hd_nn : 0 ≤ d := by linarith
  have hd_sq : d ^ 2 = 6 - 4 * Real.sqrt 2 := by
    dsimp [d]; nlinarith
  have hd_sq_le1 : d ^ 2 ≤ 1 := by
    have h4 : 5 < 4 * Real.sqrt 2 := by nlinarith
    linarith
  let V₀ : T := ⟨!₂[0, 0], mem_triangle hT (by norm_num) (by norm_num) (by norm_num)⟩
  let V₁ : T := ⟨!₂[1, 0], mem_triangle hT (by norm_num) (by norm_num) (by norm_num)⟩
  let V₂ : T := ⟨!₂[0, 1], mem_triangle hT (by norm_num) (by norm_num) (by norm_num)⟩
  let H₁ : T := ⟨!₂[2 - Real.sqrt 2, Real.sqrt 2 - 1],
    mem_triangle hT (by linarith) (by linarith) (by linarith)⟩
  let H₂ : T := ⟨!₂[Real.sqrt 2 - 1, 2 - Real.sqrt 2],
    mem_triangle hT (by linarith) (by linarith) (by linarith)⟩
  let P₁ : T := ⟨!₂[Real.sqrt 2 - 1, 0],
    mem_triangle hT (by linarith) (by norm_num) (by linarith)⟩
  let P₂ : T := ⟨!₂[0, Real.sqrt 2 - 1],
    mem_triangle hT (by norm_num) (by linarith) (by linarith)⟩
  by_contra h_none
  push Not at h_none
  have h_ne : ∀ p q : T, d ≤ dist p.1 q.1 → Tcolors p ≠ Tcolors q :=
    fun p q hdist hcol => absurd hdist (not_le_of_gt (h_none p q hcol))
  have hV01 : Tcolors V₀ ≠ Tcolors V₁ := h_ne V₀ V₁ (dist_ge_of_sq_ge hd_nn (by
    rw [dist_sq_eucl2]; nlinarith))
  have hV02 : Tcolors V₀ ≠ Tcolors V₂ := h_ne V₀ V₂ (dist_ge_of_sq_ge hd_nn (by
    rw [dist_sq_eucl2]; nlinarith))
  have hV12 : Tcolors V₁ ≠ Tcolors V₂ := h_ne V₁ V₂ (dist_ge_of_sq_ge hd_nn (by
    rw [dist_sq_eucl2]; nlinarith))
  have hH10 : Tcolors H₁ ≠ Tcolors V₀ := h_ne H₁ V₀ (dist_ge_of_sq_ge hd_nn (by
    rw [dist_sq_eucl2]; nlinarith))
  have hH11 : Tcolors H₁ ≠ Tcolors V₁ := h_ne H₁ V₁ (dist_ge_of_sq_ge hd_nn (by
    rw [dist_sq_eucl2]; nlinarith))
  have hH12 : Tcolors H₁ ≠ Tcolors V₂ := h_ne H₁ V₂ (dist_ge_of_sq_ge hd_nn (by
    rw [dist_sq_eucl2]; nlinarith))
  have hH20 : Tcolors H₂ ≠ Tcolors V₀ := h_ne H₂ V₀ (dist_ge_of_sq_ge hd_nn (by
    rw [dist_sq_eucl2]; nlinarith))
  have hH21 : Tcolors H₂ ≠ Tcolors V₁ := h_ne H₂ V₁ (dist_ge_of_sq_ge hd_nn (by
    rw [dist_sq_eucl2]; nlinarith))
  have hH22 : Tcolors H₂ ≠ Tcolors V₂ := h_ne H₂ V₂ (dist_ge_of_sq_ge hd_nn (by
    rw [dist_sq_eucl2]; nlinarith))
  have hP1V1 : Tcolors P₁ ≠ Tcolors V₁ := h_ne P₁ V₁ (dist_ge_of_sq_ge hd_nn (by
    rw [dist_sq_eucl2]; nlinarith))
  have hP1V2 : Tcolors P₁ ≠ Tcolors V₂ := h_ne P₁ V₂ (dist_ge_of_sq_ge hd_nn (by
    rw [dist_sq_eucl2]; nlinarith))
  have hP1H2 : Tcolors P₁ ≠ Tcolors H₂ := h_ne P₁ H₂ (dist_ge_of_sq_ge hd_nn (by
    rw [dist_sq_eucl2]; nlinarith))
  have hP2V1 : Tcolors P₂ ≠ Tcolors V₁ := h_ne P₂ V₁ (dist_ge_of_sq_ge hd_nn (by
    rw [dist_sq_eucl2]; nlinarith))
  have hP2V2 : Tcolors P₂ ≠ Tcolors V₂ := h_ne P₂ V₂ (dist_ge_of_sq_ge hd_nn (by
    rw [dist_sq_eucl2]; nlinarith))
  have hP2H1 : Tcolors P₂ ≠ Tcolors H₁ := h_ne P₂ H₁ (dist_ge_of_sq_ge hd_nn (by
    rw [dist_sq_eucl2]; nlinarith))
  have hP1P2 : Tcolors P₁ ≠ Tcolors P₂ := h_ne P₁ P₂ (dist_ge_of_sq_ge hd_nn (by
    rw [dist_sq_eucl2]; nlinarith))
  have hcV0 := (Tcolors V₀).isLt
  have hcV1 := (Tcolors V₁).isLt
  have hcV2 := (Tcolors V₂).isLt
  have hcH1 := (Tcolors H₁).isLt
  have hcH2 := (Tcolors H₂).isLt
  have hcP1 := (Tcolors P₁).isLt
  have hcP2 := (Tcolors P₂).isLt
  simp only [ne_eq, Fin.ext_iff] at hV01 hV02 hV12 hH10 hH11 hH12 hH20 hH21 hH22 hP1V1 hP1V2 hP1H2 hP2V1 hP2V2 hP2H1 hP1P2
  omega

end Thsis.Unit175
