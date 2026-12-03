import Statements.PutnamBench.Putnam1973A1

open Nat Set MeasureTheory Topology Filter
open PutnamBench

namespace Thsis.Unit95

private lemma hpart1_alg : ∀ a b c : ℝ, 0 ≤ a → a ≤ 1/2 → 0 ≤ b → b ≤ 1/2 → 0 ≤ c → c ≤ 1/2 →
    1/4 ≤ a * b * c + (1 - a) * (1 - b) * (1 - c) := by
  intro a b c ha0 ha2 hb0 hb2 hc0 hc2
  have h1 : 0 ≤ (1 - 2 * a) * ((1 - b) * (1 - c) - 1 / 4) :=
    mul_nonneg (by linarith) (by nlinarith)
  have h2 : 0 ≤ 2 * a * ((1 / 2 - b) * (1 / 2 - c)) :=
    mul_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))
  linarith

private lemma hpart2_alg : ∀ x y z : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → 0 ≤ z → z ≤ 1 →
    z * (1 - y) ≤ x * y * z + (1 - x) * (1 - y) * (1 - z) ∨
    x * (1 - z) ≤ x * y * z + (1 - x) * (1 - y) * (1 - z) ∨
    y * (1 - x) ≤ x * y * z + (1 - x) * (1 - y) * (1 - z) := by
  intro x y z hx hx' hy hy' hz hz'
  have hx₁ : 0 ≤ 1 - x := by linarith
  have hy₁ : 0 ≤ 1 - y := by linarith
  have hz₁ : 0 ≤ 1 - z := by linarith
  by_cases h1 : x ≤ 1 / 2 ∧ y ≤ 1 / 2 ∧ z ≤ 1 / 2
  · have hM : (1 / 4 : ℝ) ≤ x * y * z + (1 - x) * (1 - y) * (1 - z) :=
      hpart1_alg x y z hx h1.1 hy h1.2.1 hz h1.2.2
    by_contra hcon
    push Not at hcon
    have hu : (1 / 4 : ℝ) < z * (1 - y) := by linarith
    have hv : (1 / 4 : ℝ) < x * (1 - z) := by linarith
    have hw : (1 / 4 : ℝ) < y * (1 - x) := by linarith
    have hprod1 : (1 / 4 : ℝ) ^ 3 < (z * (1 - y)) * (x * (1 - z)) * (y * (1 - x)) := by
      nlinarith [mul_pos (by linarith : (0 : ℝ) < 1 / 4) (by linarith : (0 : ℝ) < z * (1 - y))]
    have hprod2 : x * (1 - x) ≤ 1 / 4 := by nlinarith [sq_nonneg (x - 1 / 2)]
    have hprod3 : y * (1 - y) ≤ 1 / 4 := by nlinarith [sq_nonneg (y - 1 / 2)]
    have hprod4 : z * (1 - z) ≤ 1 / 4 := by nlinarith [sq_nonneg (z - 1 / 2)]
    have hprod5 : (z * (1 - y)) * (x * (1 - z)) * (y * (1 - x)) ≤ (1 / 4 : ℝ) ^ 3 := by
      have h1' : (z * (1 - y)) * (x * (1 - z)) * (y * (1 - x)) = (x * (1 - x)) * (y * (1 - y)) * (z * (1 - z)) := by ring
      rw [h1']
      nlinarith [mul_nonneg hx hx₁, mul_nonneg hy hy₁, mul_nonneg hz hz₁]
    linarith
  · by_cases h2 : 1 / 2 ≤ x ∧ 1 / 2 ≤ y ∧ 1 / 2 ≤ z
    · have hM : (1 / 4 : ℝ) ≤ (1 - x) * (1 - y) * (1 - z) + (1 - (1 - x)) * (1 - (1 - y)) * (1 - (1 - z)) :=
        hpart1_alg (1 - x) (1 - y) (1 - z) hx₁ (by linarith) hy₁ (by linarith) hz₁ (by linarith)
      have hM' : (1 / 4 : ℝ) ≤ x * y * z + (1 - x) * (1 - y) * (1 - z) := by linarith
      by_contra hcon
      push Not at hcon
      have hu : (1 / 4 : ℝ) < z * (1 - y) := by linarith
      have hv : (1 / 4 : ℝ) < x * (1 - z) := by linarith
      have hw : (1 / 4 : ℝ) < y * (1 - x) := by linarith
      have hprod2 : x * (1 - x) ≤ 1 / 4 := by nlinarith [sq_nonneg (x - 1 / 2)]
      have hprod3 : y * (1 - y) ≤ 1 / 4 := by nlinarith [sq_nonneg (y - 1 / 2)]
      have hprod4 : z * (1 - z) ≤ 1 / 4 := by nlinarith [sq_nonneg (z - 1 / 2)]
      have hprod5 : (z * (1 - y)) * (x * (1 - z)) * (y * (1 - x)) ≤ (1 / 4 : ℝ) ^ 3 := by
        have h1' : (z * (1 - y)) * (x * (1 - z)) * (y * (1 - x)) = (x * (1 - x)) * (y * (1 - y)) * (z * (1 - z)) := by ring
        rw [h1']
        nlinarith [mul_nonneg hx hx₁, mul_nonneg hy hy₁, mul_nonneg hz hz₁]
      nlinarith
    · have hstep : (x ≤ 1 / 2 ∧ 1 / 2 ≤ z) ∨ (y ≤ 1 / 2 ∧ 1 / 2 ≤ x) ∨ (z ≤ 1 / 2 ∧ 1 / 2 ≤ y) := by
        by_contra hc
        push Not at hc
        by_cases hx_le : x ≤ 1 / 2
        · have hz_lt : z < 1 / 2 := hc.1 hx_le
          have hy_lt : y < 1 / 2 := hc.2.2 hz_lt.le
          exact h1 ⟨hx_le, hy_lt.le, hz_lt.le⟩
        · push Not at hx_le
          have hy_gt : 1 / 2 < y := by
            by_contra hy_le; push Not at hy_le; exact absurd (hc.2.1 hy_le) (by linarith)
          have hz_gt : 1 / 2 < z := by
            by_contra hz_le; push Not at hz_le; exact absurd (hc.2.2 hz_le) (by linarith)
          exact h2 ⟨hx_le.le, hy_gt.le, hz_gt.le⟩
      rcases hstep with ⟨hx2, hz2⟩ | ⟨hy2, hx2⟩ | ⟨hz2, hy2⟩
      · right; left
        have : (2 * z - 1) * (x * y) + (1 - z) * ((1 - 2 * x) * (1 - y)) ≥ 0 :=
          add_nonneg (mul_nonneg (by linarith) (mul_nonneg hx hy))
            (mul_nonneg hz₁ (mul_nonneg (by linarith) hy₁))
        linarith
      · right; right
        have : (2 * x - 1) * (y * z) + (1 - x) * ((1 - 2 * y) * (1 - z)) ≥ 0 :=
          add_nonneg (mul_nonneg (by linarith) (mul_nonneg hy hz))
            (mul_nonneg hx₁ (mul_nonneg (by linarith) hz₁))
        linarith
      · left
        have : (2 * y - 1) * (z * x) + (1 - y) * ((1 - 2 * z) * (1 - x)) ≥ 0 :=
          add_nonneg (mul_nonneg (by linarith) (mul_nonneg hz hx))
            (mul_nonneg hy₁ (mul_nonneg (by linarith) hx₁))
        linarith

private lemma hseg_dist : ∀ (P Q R : EuclideanSpace ℝ (Fin 2)) (t : ℝ),
    0 ≤ t → 0 ≤ 1 - t → (1 - t) • P + t • Q = R →
    dist P R = t * dist P Q ∧ dist R Q = (1 - t) * dist P Q := by
  intro P Q R t ht0 ht1 hR
  have h1 : P - R = t • (P - Q) := by
    rw [← hR]; ext i; simp; ring
  have h2 : R - Q = (1 - t) • (P - Q) := by
    rw [← hR]; ext i; simp; ring
  constructor
  · rw [dist_eq_norm, dist_eq_norm, h1, norm_smul, Real.norm_of_nonneg ht0]
  · rw [dist_eq_norm, dist_eq_norm, h2, norm_smul, Real.norm_of_nonneg ht1]

private noncomputable def det2 (u v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  u 0 * v 1 - v 0 * u 1

private noncomputable def stdTri : Set (EuclideanSpace ℝ (Fin 2)) :=
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  convexHull ℝ {0, b 0, b 1}

private lemma hvol_tri (P Q R : EuclideanSpace ℝ (Fin 2)) :
    volume (convexHull ℝ {P, Q, R}) = ENNReal.ofReal |det2 (Q - P) (R - P)| * volume stdTri := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    b.constr ℝ ![Q - P, R - P]
  let T : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    AffineMap.mk (fun v => P + L v) L (fun v w => by simp [map_add]; abel)
  have hT_img : T '' stdTri = convexHull ℝ {P, Q, R} := by
    dsimp only [stdTri]
    rw [AffineMap.image_convexHull]
    congr 1
    ext w
    simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff, T, AffineMap.coe_mk]
    constructor
    · rintro ⟨v, rfl | rfl | rfl, rfl⟩
      · left; simp
      · right; left; simp [L, b]
      · right; right; simp [L, b]
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, Or.inl rfl, by simp⟩
      · exact ⟨b 0, Or.inr (Or.inl rfl), by simp [L, b]⟩
      · exact ⟨b 1, Or.inr (Or.inr rfl), by simp [L, b]⟩
  have hT_eq : T '' stdTri = (fun w => P + w) '' (L '' stdTri) := by
    ext w
    simp only [Set.mem_image, T, AffineMap.coe_mk]
    constructor
    · rintro ⟨v, hv, rfl⟩; exact ⟨L v, ⟨v, hv, rfl⟩, rfl⟩
    · rintro ⟨u, ⟨v, hv, rfl⟩, rfl⟩; exact ⟨v, hv, rfl⟩
  have hdetL : LinearMap.det L = det2 (Q - P) (R - P) := by
    rw [← LinearMap.det_toMatrix b L, Matrix.det_fin_two]
    have h00 : (LinearMap.toMatrix b b L) 0 0 = (Q - P) 0 := by
      rw [LinearMap.toMatrix_apply, b.constr_basis]; simp [b]
    have h10 : (LinearMap.toMatrix b b L) 1 0 = (Q - P) 1 := by
      rw [LinearMap.toMatrix_apply, b.constr_basis]; simp [b]
    have h01 : (LinearMap.toMatrix b b L) 0 1 = (R - P) 0 := by
      rw [LinearMap.toMatrix_apply, b.constr_basis]; simp [b]
    have h11 : (LinearMap.toMatrix b b L) 1 1 = (R - P) 1 := by
      rw [LinearMap.toMatrix_apply, b.constr_basis]; simp [b]
    rw [h00, h10, h01, h11]
    rfl
  have himg_eq : (fun w => P + w) '' (L '' stdTri) = (fun w => -P + w) ⁻¹' (L '' stdTri) := by
    ext w
    simp only [Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨u, hu, rfl⟩; simpa using hu
    · intro hw; exact ⟨-P + w, hw, by simp⟩
  rw [← hT_img, hT_eq, himg_eq, measure_preimage_add, Measure.addHaar_image_linearMap, hdetL]

private lemma h14_eq : (1 / 4 : ENNReal) = ENNReal.ofReal (1 / 4) := by
  rw [show (1 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num, ENNReal.ofReal_inv_of_pos (by norm_num),
    ENNReal.ofReal_ofNat, one_div]

/-- Unit 95: PutnamBench.putnam_1973_a1 (Putnam 1973 A1). Prove exactly this statement; do not change it. -/
theorem proof (A B C X Y Z : EuclideanSpace ℝ (Fin 2))
(hnoncol : ¬Collinear ℝ {A, B, C})
(hX : X ∈ segment ℝ B C)
(hY : Y ∈ segment ℝ C A)
(hZ : Z ∈ segment ℝ A B)
: ((dist B X ≤ dist X C ∧ dist C Y ≤ dist Y A ∧ dist A Z ≤ dist Z B) →
volume (convexHull ℝ {X, Y, Z}) ≥ (1/4) * volume (convexHull ℝ {A, B, C})) ∧
sInf {volume (convexHull ℝ {A, Z, Y}), volume (convexHull ℝ {B, X, Z}), volume (convexHull ℝ {C, Y, X})} ≤ volume (convexHull ℝ {X, Y, Z}) := by
  obtain ⟨x₁, x, hx₁, hx, hxx₁, hX_eq⟩ := hX
  obtain ⟨y₁, y, hy₁, hy, hyy₁, hY_eq⟩ := hY
  obtain ⟨z₁, z, hz₁, hz, hzz₁, hZ_eq⟩ := hZ
  have hx1 : x₁ = 1 - x := by linarith
  have hy1 : y₁ = 1 - y := by linarith
  have hz1 : z₁ = 1 - z := by linarith
  rw [hx1] at hx₁ hX_eq
  rw [hy1] at hy₁ hY_eq
  rw [hz1] at hz₁ hZ_eq
  set D : ℝ := det2 (B - A) (C - A)
  have hdet_AZY : det2 (Z - A) (Y - A) = z * (1 - y) * D := by
    have hZ' : Z - A = z • (B - A) := by rw [← hZ_eq]; module
    have hY' : Y - A = (1 - y) • (C - A) := by rw [← hY_eq]; module
    rw [hZ', hY']
    dsimp only [det2, D]
    simp only [PiLp.smul_apply, smul_eq_mul]
    ring
  have hdet_BXZ : det2 (X - B) (Z - B) = x * (1 - z) * D := by
    have hX' : X - B = x • ((C - A) - (B - A)) := by rw [← hX_eq]; module
    have hZ' : Z - B = (1 - z) • (-(B - A)) := by rw [← hZ_eq]; module
    rw [hX', hZ']
    dsimp only [det2, D]
    simp only [PiLp.smul_apply, PiLp.sub_apply, PiLp.neg_apply, smul_eq_mul]
    ring
  have hdet_CYX : det2 (Y - C) (X - C) = y * (1 - x) * D := by
    have hY' : Y - C = y • (-(C - A)) := by rw [← hY_eq]; module
    have hX' : X - C = (1 - x) • ((B - A) - (C - A)) := by rw [← hX_eq]; module
    rw [hY', hX']
    dsimp only [det2, D]
    simp only [PiLp.smul_apply, PiLp.sub_apply, PiLp.neg_apply, smul_eq_mul]
    ring
  have hdet_XYZ : det2 (Y - X) (Z - X) = (x * y * z + (1 - x) * (1 - y) * (1 - z)) * D := by
    have hYX : Y - X = (1 - y - x) • (C - A) + y • (0 : EuclideanSpace ℝ (Fin 2)) - (1 - x) • (B - A) := by
      rw [← hY_eq, ← hX_eq]; module
    have hZX : Z - X = (z - (1 - x)) • (B - A) - x • (C - A) := by
      rw [← hZ_eq, ← hX_eq]; module
    rw [hYX, hZX]
    dsimp only [det2, D]
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul]
    ring
  have hM_nonneg : 0 ≤ x * y * z + (1 - x) * (1 - y) * (1 - z) := by positivity
  have hu_nonneg : 0 ≤ z * (1 - y) := by positivity
  have hv_nonneg : 0 ≤ x * (1 - z) := by positivity
  have hw_nonneg : 0 ≤ y * (1 - x) := by positivity
  have hvol_ABC : volume (convexHull ℝ {A, B, C}) = ENNReal.ofReal |D| * volume stdTri := hvol_tri A B C
  have hvol_AZY : volume (convexHull ℝ {A, Z, Y}) = ENNReal.ofReal (z * (1 - y)) * (ENNReal.ofReal |D| * volume stdTri) := by
    rw [hvol_tri A Z Y, hdet_AZY, abs_mul, abs_of_nonneg hu_nonneg, ENNReal.ofReal_mul hu_nonneg, mul_assoc]
  have hvol_BXZ : volume (convexHull ℝ {B, X, Z}) = ENNReal.ofReal (x * (1 - z)) * (ENNReal.ofReal |D| * volume stdTri) := by
    rw [hvol_tri B X Z, hdet_BXZ, abs_mul, abs_of_nonneg hv_nonneg, ENNReal.ofReal_mul hv_nonneg, mul_assoc]
  have hvol_CYX : volume (convexHull ℝ {C, Y, X}) = ENNReal.ofReal (y * (1 - x)) * (ENNReal.ofReal |D| * volume stdTri) := by
    rw [hvol_tri C Y X, hdet_CYX, abs_mul, abs_of_nonneg hw_nonneg, ENNReal.ofReal_mul hw_nonneg, mul_assoc]
  have hvol_XYZ : volume (convexHull ℝ {X, Y, Z}) =
      ENNReal.ofReal (x * y * z + (1 - x) * (1 - y) * (1 - z)) * (ENNReal.ofReal |D| * volume stdTri) := by
    rw [hvol_tri X Y Z, hdet_XYZ, abs_mul, abs_of_nonneg hM_nonneg, ENNReal.ofReal_mul hM_nonneg, mul_assoc]
  constructor
  · rintro ⟨hBX, hCY, hAZ⟩
    have hBC : B ≠ C := fun h => hnoncol (by rw [h]; simpa using collinear_pair ℝ A C)
    have hCA : C ≠ A := fun h => hnoncol (by rw [h]; exact (collinear_pair ℝ A B).subset (by rintro p (rfl | rfl | rfl) <;> simp))
    have hAB : A ≠ B := fun h => hnoncol (by rw [h]; simpa using collinear_pair ℝ B C)
    obtain ⟨hBX', hXC'⟩ := hseg_dist B C X x hx hx₁ hX_eq
    obtain ⟨hCY', hYA'⟩ := hseg_dist C A Y y hy hy₁ hY_eq
    obtain ⟨hAZ', hZB'⟩ := hseg_dist A B Z z hz hz₁ hZ_eq
    have hx2 : x ≤ 1 / 2 := by
      have hmul : x * dist B C ≤ (1 - x) * dist B C := by rwa [← hBX', ← hXC']
      linarith [le_of_mul_le_mul_right hmul (dist_pos.mpr hBC)]
    have hy2 : y ≤ 1 / 2 := by
      have hmul : y * dist C A ≤ (1 - y) * dist C A := by rwa [← hCY', ← hYA']
      linarith [le_of_mul_le_mul_right hmul (dist_pos.mpr hCA)]
    have hz2 : z ≤ 1 / 2 := by
      have hmul : z * dist A B ≤ (1 - z) * dist A B := by rwa [← hAZ', ← hZB']
      linarith [le_of_mul_le_mul_right hmul (dist_pos.mpr hAB)]
    have hle : (1 / 4 : ℝ) ≤ x * y * z + (1 - x) * (1 - y) * (1 - z) :=
      hpart1_alg x y z hx hx2 hy hy2 hz hz2
    rw [hvol_XYZ, hvol_ABC, h14_eq]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal hle) le_rfl
  · have hx' : x ≤ 1 := sub_nonneg.mp hx₁
    have hy' : y ≤ 1 := sub_nonneg.mp hy₁
    have hz' : z ≤ 1 := sub_nonneg.mp hz₁
    have hmin_real := hpart2_alg x y z hx hx' hy hy' hz hz'
    rcases hmin_real with h | h | h
    · exact (sInf_le (Set.mem_insert _ _)).trans
        (by rw [hvol_AZY, hvol_XYZ]; exact mul_le_mul' (ENNReal.ofReal_le_ofReal h) le_rfl)
    · exact (sInf_le (Set.mem_insert_of_mem _ (Set.mem_insert _ _))).trans
        (by rw [hvol_BXZ, hvol_XYZ]; exact mul_le_mul' (ENNReal.ofReal_le_ofReal h) le_rfl)
    · exact (sInf_le (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))).trans
        (by rw [hvol_CYX, hvol_XYZ]; exact mul_le_mul' (ENNReal.ofReal_le_ofReal h) le_rfl)

end Thsis.Unit95

