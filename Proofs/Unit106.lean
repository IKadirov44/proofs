import Statements.PutnamBench.Putnam1975B2

open Polynomial Real Complex Matrix Filter Topology
open PutnamBench

namespace Thsis.Unit106

/-- Unit 106: PutnamBench.putnam_1975_b2 (Putnam 1975 B2). Prove exactly this statement; do not change it. -/
theorem proof (slab : (Fin 3 → ℝ) → ℝ → ℝ → Set (Fin 3 → ℝ))
(hslab : slab = fun normal offset thickness => {x : Fin 3 → ℝ | offset < normal ⬝ᵥ x ∧ normal ⬝ᵥ x < offset + thickness})
(normals : ℕ → (Fin 3 → ℝ))
(offsets : ℕ → ℝ)
(thicknesses : ℕ → ℝ)
(hnormalsunit : ∀ i : ℕ, ‖normals i‖ = 1)
(hthicknessespos : ∀ i : ℕ, thicknesses i > 0)
(hthicknessesconv : ∃ C : ℝ, Tendsto (fun i : ℕ => ∑ j ∈ Finset.range i, thicknesses j) atTop (𝓝 C))
: Set.univ ≠ ⋃ i : ℕ, slab (normals i) (offsets i) (thicknesses i) := by
  intro h_cov
  obtain ⟨C, hC⟩ := hthicknessesconv
  have hC_ge : ∀ N : ℕ, ∑ j ∈ Finset.range N, thicknesses j ≤ C := by
    intro N
    apply ge_of_tendsto hC
    rw [eventually_atTop]
    refine ⟨N, fun M hNM => ?_⟩
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hNM)
      (fun j _ _ => (hthicknessespos j).le)
  have h_tsum_le : ∑' i : ℕ, ENNReal.ofReal (thicknesses i) ≤ ENNReal.ofReal C := by
    rw [ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun s => ?_
    rcases s.eq_empty_or_nonempty with rfl | hs_ne
    · simp
    · obtain ⟨M, hM⟩ := Finset.exists_nat_subset_range s
      calc ∑ i ∈ s, ENNReal.ofReal (thicknesses i)
          ≤ ∑ i ∈ Finset.range M, ENNReal.ofReal (thicknesses i) :=
            Finset.sum_le_sum_of_subset hM
        _ = ENNReal.ofReal (∑ i ∈ Finset.range M, thicknesses i) :=
            (ENNReal.ofReal_sum_of_nonneg (fun j _ => (hthicknessespos j).le)).symm
        _ ≤ ENNReal.ofReal C := ENNReal.ofReal_le_ofReal (hC_ge M)
  let R : ℝ := max C 0 + 1
  have hR_pos : 0 < R := by positivity
  let B : Set (Fin 3 → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (-R) R)
  have hB_vol : MeasureTheory.volume B = ENNReal.ofReal (2 * R) ^ 3 := by
    change (MeasureTheory.Measure.pi (fun _ : Fin 3 => MeasureTheory.volume))
      (Set.pi Set.univ (fun _ => Set.Icc (-R) R)) = _
    rw [MeasureTheory.Measure.pi_pi]
    simp [Real.volume_Icc, show R - -R = 2 * R by ring]
  have h_slab_vol : ∀ i : ℕ,
      MeasureTheory.volume (B ∩ slab (normals i) (offsets i) (thicknesses i)) ≤
        ENNReal.ofReal (2 * R) ^ 2 * ENNReal.ofReal (thicknesses i) := by
    intro i
    have h_ex_k : ∃ k : Fin 3, |normals i k| = 1 := by
      have h_sup : ‖normals i‖₊ = Finset.univ.sup (fun k : Fin 3 => ‖normals i k‖₊) :=
        Pi.nnnorm_def (normals i)
      obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 3))
        Finset.univ_nonempty (fun k => ‖normals i k‖₊)
      refine ⟨k, ?_⟩
      have h1 : (‖normals i‖₊ : ℝ) = 1 := hnormalsunit i
      have h2 : (‖normals i k‖₊ : ℝ) = |normals i k| := rfl
      rw [← h2, ← hk, ← h_sup, h1]
    obtain ⟨k, hk⟩ := h_ex_k
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) k
    have he_mp : MeasureTheory.MeasurePreserving e MeasureTheory.volume MeasureTheory.volume :=
      MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) k
    have h_meas_slab : MeasurableSet (slab (normals i) (offsets i) (thicknesses i)) := by
      rw [hslab]
      have h_cont : Continuous (fun x : Fin 3 → ℝ => normals i ⬝ᵥ x) :=
        continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)
      exact (isOpen_Ioi.preimage h_cont).measurableSet.inter
        (isOpen_Iio.preimage h_cont).measurableSet
    have h_meas_B : MeasurableSet B :=
      MeasurableSet.univ_pi fun _ => measurableSet_Icc
    have h_meas_S : MeasurableSet (e.symm ⁻¹' (B ∩ slab (normals i) (offsets i) (thicknesses i))) :=
      (h_meas_B.inter h_meas_slab).preimage e.symm.measurable
    have h_eq_vol : MeasureTheory.volume (B ∩ slab (normals i) (offsets i) (thicknesses i)) =
        MeasureTheory.volume (e.symm ⁻¹' (B ∩ slab (normals i) (offsets i) (thicknesses i))) :=
      (he_mp.symm.measure_preimage (h_meas_B.inter h_meas_slab).nullMeasurableSet).symm
    rw [h_eq_vol, MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_apply_symm h_meas_S]
    let B2 : Set (Fin 2 → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (-R) R)
    have hB2_vol : MeasureTheory.volume B2 = ENNReal.ofReal (2 * R) ^ 2 := by
      change (MeasureTheory.Measure.pi (fun _ : Fin 2 => MeasureTheory.volume))
        (Set.pi Set.univ (fun _ => Set.Icc (-R) R)) = _
      rw [MeasureTheory.Measure.pi_pi]
      simp [Real.volume_Icc, show R - -R = 2 * R by ring]
    have h_sec : ∀ y : Fin 2 → ℝ,
        MeasureTheory.volume {t : ℝ | (t, y) ∈ e.symm ⁻¹' (B ∩ slab (normals i) (offsets i) (thicknesses i))} ≤
          B2.indicator (fun _ => ENNReal.ofReal (thicknesses i)) y := by
      intro y
      by_cases hy : y ∈ B2
      · rw [Set.indicator_of_mem hy]
        let rest : ℝ := ∑ j : Fin 2, normals i (k.succAbove j) * y j
        have h_dot : ∀ t : ℝ, normals i ⬝ᵥ e.symm (t, y) = normals i k * t + rest := by
          intro t
          simp only [dotProduct, e, MeasurableEquiv.piFinSuccAbove_symm_apply]
          rw [Fin.sum_univ_succAbove _ k]
          simp [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, rest]
        have h_sub : {t : ℝ | (t, y) ∈ e.symm ⁻¹' (B ∩ slab (normals i) (offsets i) (thicknesses i))} ⊆
            {t : ℝ | offsets i < normals i k * t + rest ∧ normals i k * t + rest < offsets i + thicknesses i} := by
          intro t ht
          have ht_slab := ht.2
          rw [hslab] at ht_slab
          simpa [h_dot t] using ht_slab
        refine (MeasureTheory.measure_mono h_sub).trans ?_
        rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hk with hk1 | hk1
        · have h_eq_Ioo : {t : ℝ | offsets i < normals i k * t + rest ∧
              normals i k * t + rest < offsets i + thicknesses i} =
              Set.Ioo (offsets i - rest) (offsets i + thicknesses i - rest) := by
            ext t
            simp only [Set.mem_setOf_eq, Set.mem_Ioo, hk1, one_mul]
            constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
          rw [h_eq_Ioo, Real.volume_Ioo]
          have h_len : offsets i + thicknesses i - rest - (offsets i - rest) = thicknesses i := by ring
          rw [h_len]
        · have h_eq_Ioo : {t : ℝ | offsets i < normals i k * t + rest ∧
              normals i k * t + rest < offsets i + thicknesses i} =
              Set.Ioo (rest - offsets i - thicknesses i) (rest - offsets i) := by
            ext t
            simp only [Set.mem_setOf_eq, Set.mem_Ioo, hk1, neg_one_mul]
            constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
          rw [h_eq_Ioo, Real.volume_Ioo]
          have h_len : rest - offsets i - (rest - offsets i - thicknesses i) = thicknesses i := by ring
          rw [h_len]
      · rw [Set.indicator_of_notMem hy]
        have h_empty : {t : ℝ | (t, y) ∈ e.symm ⁻¹' (B ∩ slab (normals i) (offsets i) (thicknesses i))} = ∅ := by
          ext t
          simp only [Set.mem_setOf_eq, Set.mem_preimage, Set.mem_inter_iff, Set.mem_empty_iff_false,
            iff_false, not_and]
          intro htB _
          exfalso
          apply hy
          intro j _
          have := htB (k.succAbove j) (Set.mem_univ _)
          simpa [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNth_apply_succAbove] using this
        rw [h_empty, MeasureTheory.measure_empty]
    calc ∫⁻ y : Fin 2 → ℝ,
            MeasureTheory.volume {t : ℝ | (t, y) ∈ e.symm ⁻¹' (B ∩ slab (normals i) (offsets i) (thicknesses i))}
            ∂MeasureTheory.volume
        ≤ ∫⁻ y : Fin 2 → ℝ, B2.indicator (fun _ => ENNReal.ofReal (thicknesses i)) y
            ∂MeasureTheory.volume := MeasureTheory.lintegral_mono h_sec
      _ = ENNReal.ofReal (thicknesses i) * MeasureTheory.volume B2 := by
          rw [MeasureTheory.lintegral_indicator (MeasurableSet.univ_pi fun _ => measurableSet_Icc),
            MeasureTheory.lintegral_const, MeasureTheory.Measure.restrict_apply MeasurableSet.univ,
            Set.univ_inter]
      _ = ENNReal.ofReal (2 * R) ^ 2 * ENNReal.ofReal (thicknesses i) := by
          rw [hB2_vol, mul_comm]
  have hB_le : MeasureTheory.volume B ≤
      ∑' i : ℕ, MeasureTheory.volume (B ∩ slab (normals i) (offsets i) (thicknesses i)) := by
    have h_sub : B ⊆ ⋃ i : ℕ, (B ∩ slab (normals i) (offsets i) (thicknesses i)) := by
      intro x hx
      have hx_cov : x ∈ ⋃ i : ℕ, slab (normals i) (offsets i) (thicknesses i) := by
        rw [← h_cov]; trivial
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx_cov
      exact Set.mem_iUnion.mpr ⟨i, hx, hi⟩
    exact (MeasureTheory.measure_mono h_sub).trans (MeasureTheory.measure_iUnion_le _)
  have h_chain : ENNReal.ofReal (2 * R) ^ 3 ≤ ENNReal.ofReal (2 * R) ^ 2 * ENNReal.ofReal C := by
    calc ENNReal.ofReal (2 * R) ^ 3 = MeasureTheory.volume B := hB_vol.symm
      _ ≤ ∑' i : ℕ, MeasureTheory.volume (B ∩ slab (normals i) (offsets i) (thicknesses i)) := hB_le
      _ ≤ ∑' i : ℕ, (ENNReal.ofReal (2 * R) ^ 2 * ENNReal.ofReal (thicknesses i)) :=
          ENNReal.tsum_le_tsum h_slab_vol
      _ = ENNReal.ofReal (2 * R) ^ 2 * ∑' i : ℕ, ENNReal.ofReal (thicknesses i) :=
          ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal (2 * R) ^ 2 * ENNReal.ofReal C :=
          mul_le_mul_of_nonneg_left h_tsum_le zero_le
  have h_real_ineq : (2 * R) ^ 3 ≤ (2 * R) ^ 2 * C := by
    have h2R_pos : 0 < 2 * R := by linarith
    have hC_nn : 0 ≤ C := le_trans (hthicknessespos 0).le (by simpa using hC_ge 1)
    rw [← ENNReal.ofReal_pow h2R_pos.le, ← ENNReal.ofReal_pow h2R_pos.le,
      ← ENNReal.ofReal_mul (pow_nonneg h2R_pos.le 2)] at h_chain
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (pow_nonneg h2R_pos.le 2) hC_nn)).mp h_chain
  have h2R_sq_pos : 0 < (2 * R) ^ 2 := by positivity
  have h_le_C : 2 * R ≤ C := by nlinarith
  dsimp [R] at h_le_C
  linarith [le_max_left C 0]

end Thsis.Unit106

