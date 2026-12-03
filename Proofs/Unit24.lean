import Statements.PutnamBench.Putnam1964B6

open Set Function Filter Topology
open scoped RealInnerProductSpace

namespace Thsis.Unit24

private lemma parallelogram_id (x y : EuclideanSpace ℝ (Fin 2)) :
    ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  rw [norm_add_sq_real, norm_sub_sq_real]
  ring

private lemma isometry_midpoint {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hf : ∀ v w, dist v w = dist (f v) (f w)) (u v : EuclideanSpace ℝ (Fin 2)) :
    f ((2 : ℝ)⁻¹ • (u + v)) = (2 : ℝ)⁻¹ • (f u + f v) := by
  set m := (2 : ℝ)⁻¹ • (u + v)
  have hmu : m - u = (2 : ℝ)⁻¹ • (v - u) := by
    dsimp [m]
    rw [smul_add]
    module
  have hmv : m - v = -((2 : ℝ)⁻¹ • (v - u)) := by
    dsimp [m]
    rw [smul_add]
    module
  have hd1 : ‖f m - f u‖ = (2 : ℝ)⁻¹ * ‖v - u‖ := by
    rw [← dist_eq_norm, ← hf m u, dist_eq_norm, hmu, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hd2 : ‖f m - f v‖ = (2 : ℝ)⁻¹ * ‖v - u‖ := by
    rw [← dist_eq_norm, ← hf m v, dist_eq_norm, hmv, norm_neg, norm_smul,
      Real.norm_of_nonneg (by positivity)]
  have hd3 : ‖f v - f u‖ = ‖v - u‖ := by
    rw [← dist_eq_norm, ← hf v u, dist_eq_norm]
  have hpar := parallelogram_id (f m - f u) (f m - f v)
  have hsub : (f m - f u) - (f m - f v) = f v - f u := by module
  have hadd : (f m - f u) + (f m - f v) = (2 : ℝ) • (f m - (2 : ℝ)⁻¹ • (f u + f v)) := by
    rw [smul_sub, smul_smul]
    norm_num
    module
  rw [hsub, hadd, norm_smul, Real.norm_of_nonneg (by positivity)] at hpar
  rw [hd1, hd2, hd3] at hpar
  have hsq : ‖f m - (2 : ℝ)⁻¹ • (f u + f v)‖ ^ 2 = 0 := by linarith
  have hnorm0 : ‖f m - (2 : ℝ)⁻¹ • (f u + f v)‖ = 0 := sq_eq_zero_iff.mp hsq
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

private lemma exists_unit_orth (w : EuclideanSpace ℝ (Fin 2)) (hw : w ≠ 0) :
    ∃ p : EuclideanSpace ℝ (Fin 2), ‖p‖ = 1 ∧ inner ℝ p w = 0 := by
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-w 1, w 0]
  have hv_inner : inner ℝ v w = 0 := by
    rw [PiLp.inner_apply]
    simp only [Fin.sum_univ_two, v, RCLike.inner_apply, conj_trivial,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hv_norm_sq : ‖v‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, v, Real.norm_eq_abs, sq_abs,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hv_pos : 0 < ‖v‖ := by nlinarith [norm_nonneg v]
  refine ⟨‖v‖⁻¹ • v, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hv_pos.ne']
  · rw [inner_smul_left, hv_inner, mul_zero]

/-- Unit 24: PutnamBench.putnam_1964_b6 (Putnam 1964 B6). Prove exactly this statement; do not change it. -/
theorem proof (D : Set (EuclideanSpace ℝ (Fin 2)))
    (hD : D = {v : EuclideanSpace ℝ (Fin 2) | dist 0 v ≤ 1})
    (cong : Set (EuclideanSpace ℝ (Fin 2)) → Set (EuclideanSpace ℝ (Fin 2)) → Prop)
    (hcong : ∀ A B, cong A B ↔ ∃ f : (EuclideanSpace ℝ (Fin 2)) → (EuclideanSpace ℝ (Fin 2)), B = f '' A ∧ ∀ v w : EuclideanSpace ℝ (Fin 2), dist v w = dist (f v) (f w))
    : (¬∃ A B : Set (EuclideanSpace ℝ (Fin 2)), cong A B ∧ A ∩ B = ∅ ∧ A ∪ B = D) := by
  rintro ⟨A, B, hAB_cong, hAB_disj, hAB_union⟩
  rcases (hcong A B).mp hAB_cong with ⟨f, rfl, hf⟩
  have hAD : A ⊆ D := by
    rw [← hAB_union]
    exact subset_union_left
  have hBD : f '' A ⊆ D := by
    rw [← hAB_union]
    exact subset_union_right
  have h0D : (0 : EuclideanSpace ℝ (Fin 2)) ∈ D := by
    rw [hD, mem_setOf_eq, dist_self]
    norm_num
  have hf0_ne : f 0 ≠ 0 := by
    intro hf0
    have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ A ∨ (0 : EuclideanSpace ℝ (Fin 2)) ∈ f '' A := by
      rw [← mem_union, hAB_union]
      exact h0D
    rcases h0_mem with h0A | ⟨q, hqA, hfq⟩
    · have h0B : (0 : EuclideanSpace ℝ (Fin 2)) ∈ f '' A := ⟨0, h0A, hf0⟩
      have h0AB : (0 : EuclideanSpace ℝ (Fin 2)) ∈ A ∩ f '' A := ⟨h0A, h0B⟩
      rw [hAB_disj] at h0AB
      exact h0AB
    · have hd0 : dist q 0 = 0 := by
        rw [hf q 0, hfq, hf0, dist_self]
      have hq0 : q = 0 := dist_eq_zero.mp hd0
      rw [hq0] at hqA
      have h0AB : (0 : EuclideanSpace ℝ (Fin 2)) ∈ A ∩ f '' A := ⟨hqA, ⟨0, hqA, hf0⟩⟩
      rw [hAB_disj] at h0AB
      exact h0AB
  have hantipodal_D : ∀ u v : EuclideanSpace ℝ (Fin 2), u ∈ D → v ∈ D → dist u v = 2 → u + v = 0 := by
    intro u v hu hv huv
    rw [hD, mem_setOf_eq, dist_zero_left] at hu hv
    rw [dist_eq_norm] at huv
    have hpar := parallelogram_id u v
    rw [huv] at hpar
    have hsq : ‖u + v‖ ^ 2 ≤ 0 := by nlinarith [norm_nonneg u, norm_nonneg v]
    have h0 : ‖u + v‖ ^ 2 = 0 := le_antisymm hsq (sq_nonneg _)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
  have hnot_both_A : ∀ p : EuclideanSpace ℝ (Fin 2), ‖p‖ = 1 → ¬(p ∈ A ∧ -p ∈ A) := by
    intro p hp ⟨hpA, hmpA⟩
    have hfpD : f p ∈ D := hBD ⟨p, hpA, rfl⟩
    have hfmpD : f (-p) ∈ D := hBD ⟨-p, hmpA, rfl⟩
    have hdist : dist (f p) (f (-p)) = 2 := by
      rw [← hf p (-p), dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ p, norm_smul,
        Real.norm_of_nonneg (by norm_num), hp, mul_one]
    have hsum := hantipodal_D (f p) (f (-p)) hfpD hfmpD hdist
    have hmid := isometry_midpoint hf p (-p)
    rw [add_neg_cancel, smul_zero, hsum, smul_zero] at hmid
    exact hf0_ne hmid
  have hnot_both_B : ∀ p : EuclideanSpace ℝ (Fin 2), ‖p‖ = 1 → ¬(p ∈ f '' A ∧ -p ∈ f '' A) := by
    intro p hp ⟨⟨u, huA, hfu⟩, ⟨v, hvA, hfv⟩⟩
    have hdist : dist u v = 2 := by
      rw [hf u v, hfu, hfv, dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ p, norm_smul,
        Real.norm_of_nonneg (by norm_num), hp, mul_one]
    have hsum := hantipodal_D u v (hAD huA) (hAD hvA) hdist
    have hmid := isometry_midpoint hf u v
    rw [hsum, smul_zero, hfu, hfv, add_neg_cancel, smul_zero] at hmid
    exact hf0_ne hmid
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ A ∨ (0 : EuclideanSpace ℝ (Fin 2)) ∈ f '' A := by
    rw [← mem_union, hAB_union]
    exact h0D
  rcases h0_mem with h0A | ⟨q₀, hq₀A, hfq₀⟩
  · rcases exists_unit_orth (f 0) hf0_ne with ⟨p, hp_norm, hp_orth⟩
    have hpD : p ∈ D := by
      rw [hD, mem_setOf_eq, dist_zero_left, hp_norm]
    have hmpD : -p ∈ D := by
      rw [hD, mem_setOf_eq, dist_zero_left, norm_neg, hp_norm]
    have hd_pos : 0 < ‖f 0‖ := norm_pos_iff.mpr hf0_ne
    have hdist_p : 1 < dist (f 0) p := by
      have hsq : 1 < dist (f 0) p ^ 2 := by
        rw [dist_eq_norm, norm_sub_sq_real, real_inner_comm, hp_orth, hp_norm]
        nlinarith
      nlinarith [dist_nonneg (x := f 0) (y := p)]
    have hdist_mp : 1 < dist (f 0) (-p) := by
      have hsq : 1 < dist (f 0) (-p) ^ 2 := by
        rw [dist_eq_norm, sub_neg_eq_add, norm_add_sq_real, real_inner_comm, hp_orth, hp_norm]
        nlinarith
      nlinarith [dist_nonneg (x := f 0) (y := -p)]
    have hp_notB : p ∉ f '' A := by
      rintro ⟨q, hqA, hfq⟩
      have hqD := hAD hqA
      rw [hD, mem_setOf_eq] at hqD
      rw [hf 0 q, hfq] at hqD
      linarith
    have hmp_notB : -p ∉ f '' A := by
      rintro ⟨q, hqA, hfq⟩
      have hqD := hAD hqA
      rw [hD, mem_setOf_eq] at hqD
      rw [hf 0 q, hfq] at hqD
      linarith
    have hpA : p ∈ A := by
      rw [← hAB_union] at hpD
      exact hpD.resolve_right hp_notB
    have hmpA : -p ∈ A := by
      rw [← hAB_union] at hmpD
      exact hmpD.resolve_right hmp_notB
    exact hnot_both_A p hp_norm ⟨hpA, hmpA⟩
  · have hq₀_ne : q₀ ≠ 0 := by
      intro hq₀
      rw [hq₀] at hfq₀
      exact hf0_ne hfq₀
    rcases exists_unit_orth q₀ hq₀_ne with ⟨p, hp_norm, hp_orth⟩
    have hpD : p ∈ D := by
      rw [hD, mem_setOf_eq, dist_zero_left, hp_norm]
    have hmpD : -p ∈ D := by
      rw [hD, mem_setOf_eq, dist_zero_left, norm_neg, hp_norm]
    have hd_pos : 0 < ‖q₀‖ := norm_pos_iff.mpr hq₀_ne
    have hdist_p : 1 < dist q₀ p := by
      have hsq : 1 < dist q₀ p ^ 2 := by
        rw [dist_eq_norm, norm_sub_sq_real, real_inner_comm, hp_orth, hp_norm]
        nlinarith
      nlinarith [dist_nonneg (x := q₀) (y := p)]
    have hdist_mp : 1 < dist q₀ (-p) := by
      have hsq : 1 < dist q₀ (-p) ^ 2 := by
        rw [dist_eq_norm, sub_neg_eq_add, norm_add_sq_real, real_inner_comm, hp_orth, hp_norm]
        nlinarith
      nlinarith [dist_nonneg (x := q₀) (y := -p)]
    have hp_notA : p ∉ A := by
      intro hpA
      have hfpD := hBD ⟨p, hpA, rfl⟩
      rw [hD, mem_setOf_eq, ← hfq₀, ← hf q₀ p] at hfpD
      linarith
    have hmp_notA : -p ∉ A := by
      intro hmpA
      have hfmpD := hBD ⟨-p, hmpA, rfl⟩
      rw [hD, mem_setOf_eq, ← hfq₀, ← hf q₀ (-p)] at hfmpD
      linarith
    have hpB : p ∈ f '' A := by
      rw [← hAB_union] at hpD
      exact hpD.resolve_left hp_notA
    have hmpB : -p ∈ f '' A := by
      rw [← hAB_union] at hmpD
      exact hmpD.resolve_left hmp_notA
    exact hnot_both_B p hp_norm ⟨hpB, hmpB⟩

end Thsis.Unit24
