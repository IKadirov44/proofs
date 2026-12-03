import Statements.PutnamBench.Putnam1972A6

open EuclideanGeometry Filter Topology Set MeasureTheory
open PutnamBench

namespace Thsis.Unit89

/-- Unit 89: PutnamBench.putnam_1972_a6 (Putnam 1972 A6). Prove exactly this statement; do not change it. -/
theorem proof (f : ℝ → ℝ)
(n : ℤ)
(hn : n ≥ 0)
(hfintegrable: IntegrableOn f (Icc 0 1))
(hfint : ∀ i ∈ Icc 0 (n-1), ∫ x in Icc 0 1, x^i*(f x) = 0)
(hfintlast : ∫ x in Icc 0 1, x^n*(f x) = 1)
: ∃ S, S ⊆ Icc (0 : ℝ) 1 ∧ MeasurableSet S ∧ volume S > 0 ∧ ∀ x ∈ S, |f x| ≥ 2^n * (n + 1) := by
  let m : ℕ := n.toNat
  have hm_eq : (m : ℤ) = n := Int.toNat_of_nonneg hn
  have h2n_eq : (2 : ℝ) ^ n * ((n : ℝ) + 1) = (2 : ℝ) ^ m * ((m : ℝ) + 1) := by
    rw [← hm_eq, zpow_natCast]
    push_cast
    rfl
  rw [h2n_eq]
  let M : ℝ := (2 : ℝ) ^ m * ((m : ℝ) + 1)
  let μ : Measure ℝ := volume.restrict (Icc 0 1)
  let g : ℝ → ℝ := hfintegrable.aestronglyMeasurable.mk f
  have hg_meas : Measurable g := hfintegrable.aestronglyMeasurable.measurable_mk
  have hfg : f =ᵐ[μ] g := hfintegrable.aestronglyMeasurable.ae_eq_mk
  have hE_null : volume {x ∈ Icc (0 : ℝ) 1 | f x ≠ g x} = 0 := by
    have h1 := ae_iff.mp hfg
    rw [Measure.restrict_apply' measurableSet_Icc] at h1
    rw [show {x ∈ Icc (0 : ℝ) 1 | f x ≠ g x} = {a | ¬f a = g a} ∩ Icc 0 1 by ext; simp [and_comm]]
    exact h1
  obtain ⟨N, hEN, hN_meas, hN_vol⟩ := exists_measurable_superset_of_null hE_null
  let T : Set ℝ := {x ∈ Icc (0 : ℝ) 1 | |g x| ≥ M}
  have hT_meas : MeasurableSet T :=
    measurableSet_Icc.inter (measurableSet_le measurable_const hg_meas.abs)
  let S : Set ℝ := T \ N
  have hS_sub : S ⊆ Icc (0 : ℝ) 1 := fun x hx => hx.1.1
  have hS_meas : MeasurableSet S := hT_meas.diff hN_meas
  have hS_bd : ∀ x ∈ S, |f x| ≥ M := by
    intro x ⟨hxT, hxN⟩
    have hfx_eq : f x = g x := by
      by_contra hne
      exact hxN (hEN ⟨hxT.1, hne⟩)
    rw [hfx_eq]
    exact hxT.2
  refine ⟨S, hS_sub, hS_meas, ?_, hS_bd⟩
  by_contra hS_le
  have hS_zero : volume S = 0 := le_antisymm (not_lt.mp hS_le) (by positivity)
  have hT_zero : volume T = 0 := by
    have hsub : T ⊆ S ∪ N := fun x hx => by
      by_cases hxN : x ∈ N
      · exact Or.inr hxN
      · exact Or.inl ⟨hx, hxN⟩
    exact measure_mono_null hsub (measure_union_null hS_zero hN_vol)
  have hf_lt_ae : ∀ᵐ x ∂μ, |f x| < M := by
    have hg_lt_ae : ∀ᵐ x ∂μ, |g x| < M := by
      rw [ae_iff, Measure.restrict_apply' measurableSet_Icc]
      have h_sub : {x | ¬|g x| < M} ∩ Icc (0 : ℝ) 1 ⊆ T := by
        intro x ⟨hx1, hx2⟩
        exact ⟨hx2, not_lt.mp hx1⟩
      exact measure_mono_null h_sub hT_zero
    filter_upwards [hfg, hg_lt_ae] with x h1 h2
    rwa [h1]
  -- Compute ∫ x in Icc 0 1, (2 * x - 1)^m * f x = 2^m
  have h_poly_int : ∫ x in Icc (0 : ℝ) 1, (2 * x - 1) ^ m * f x = (2 : ℝ) ^ m := by
    have h_exp : (fun x : ℝ => (2 * x - 1) ^ m * f x) =
        fun x => ∑ k ∈ Finset.range (m + 1),
          ((m.choose k : ℝ) * (2 : ℝ) ^ k * (-1 : ℝ) ^ (m - k)) * (x ^ k * f x) := by
      ext x
      rw [show 2 * x - 1 = 2 * x + (-1) by ring, add_pow]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_pow]
      ring
    rw [h_exp]
    have h_term_int : ∀ k ∈ Finset.range (m + 1),
        IntegrableOn (fun x : ℝ => ((m.choose k : ℝ) * (2 : ℝ) ^ k * (-1 : ℝ) ^ (m - k)) * (x ^ k * f x))
          (Icc 0 1) := by
      intro k _
      refine Integrable.const_mul ?_ _
      have h_bdd : ∃ C : ℝ, ∀ x ∈ Icc (0 : ℝ) 1, ‖x ^ k‖ ≤ C := by
        refine ⟨1, fun x ⟨hx0, hx1⟩ => ?_⟩
        rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hx0 k)]
        exact pow_le_one₀ hx0 hx1
      obtain ⟨C, hC⟩ := h_bdd
      refine hfintegrable.bdd_mul (c := C) (by fun_prop : Continuous fun x : ℝ => x ^ k).aestronglyMeasurable ?_
      rw [ae_restrict_iff' measurableSet_Icc]
      exact Eventually.of_forall hC
    rw [integral_finsetSum _ h_term_int]
    have h_sum_eq : ∑ k ∈ Finset.range (m + 1),
        ∫ x in Icc (0 : ℝ) 1, ((m.choose k : ℝ) * (2 : ℝ) ^ k * (-1 : ℝ) ^ (m - k)) * (x ^ k * f x) =
        ∑ k ∈ Finset.range (m + 1), if k = m then (2 : ℝ) ^ m else 0 := by
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [integral_const_mul]
      rw [Finset.mem_range] at hk
      by_cases hkm : k = m
      · subst hkm
        simp only [↓reduceIte, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero, mul_one]
        have h_eq_last : (fun x : ℝ => x ^ m * f x) = fun x : ℝ => x ^ n * f x := by
          ext x; rw [← hm_eq, zpow_natCast]
        rw [h_eq_last, hfintlast, mul_one]
      · have hk_lt : k < m := by omega
        have hk_mem : (k : ℤ) ∈ Icc 0 (n - 1) := ⟨Int.natCast_nonneg k, by omega⟩
        have h_eq_zero : ∫ x in Icc (0 : ℝ) 1, x ^ k * f x = 0 := by
          have h1 := hfint k hk_mem
          simpa [zpow_natCast] using h1
        rw [if_neg hkm, h_eq_zero, mul_zero]
    rw [h_sum_eq]
    simp
  -- Compute ∫ x in Icc 0 1, |2 * x - 1|^m = 1 / (m + 1)
  have h_abs_int : ∫ x in Icc (0 : ℝ) 1, |2 * x - 1| ^ m = 1 / ((m : ℝ) + 1) := by
    let S₁₂ : Set ℝ := (Ioc (0 : ℝ) (1 / 2) : Set ℝ) ∪ Ioc (1 / 2) 1
    have h_ae : (Icc (0 : ℝ) 1 : Set ℝ) =ᵐ[volume] S₁₂ := by
      have h_sub : symmDiff (Icc (0 : ℝ) 1) S₁₂ ⊆ ({0} : Set ℝ) := by
        intro x hx
        simp only [S₁₂, Set.mem_symmDiff, Set.mem_Icc, Set.mem_union, Set.mem_Ioc, Set.mem_singleton_iff] at hx ⊢
        by_contra hx0
        rcases hx with ⟨⟨h0, h1⟩, hnot⟩ | ⟨h_in, hnot⟩
        · apply hnot
          rcases le_or_gt x (1 / 2) with hle | hgt
          · left; exact ⟨lt_of_le_of_ne h0 (Ne.symm hx0), hle⟩
          · right; exact ⟨hgt, h1⟩
        · apply hnot
          rcases h_in with ⟨h0, h1⟩ | ⟨h0, h1⟩
          · exact ⟨h0.le, by linarith⟩
          · exact ⟨by linarith, h1⟩
      exact measure_symmDiff_eq_zero_iff.mp (measure_mono_null h_sub (measure_singleton 0))
    rw [setIntegral_congr_set h_ae]
    have h_disj : Disjoint (Ioc (0 : ℝ) (1 / 2)) (Ioc (1 / 2) 1) := by
      rw [Set.disjoint_left]
      intro x hx1 hx2
      linarith [hx1.2, hx2.1]
    have h_int1 : IntegrableOn (fun x : ℝ => |2 * x - 1| ^ m) (Ioc 0 (1 / 2)) :=
      (by fun_prop : Continuous fun x : ℝ => |2 * x - 1| ^ m).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have h_int2 : IntegrableOn (fun x : ℝ => |2 * x - 1| ^ m) (Ioc (1 / 2) 1) :=
      (by fun_prop : Continuous fun x : ℝ => |2 * x - 1| ^ m).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    rw [setIntegral_union h_disj measurableSet_Ioc h_int1 h_int2]
    have h_part1 : ∫ x in Ioc (0 : ℝ) (1 / 2), |2 * x - 1| ^ m = 1 / (2 * ((m : ℝ) + 1)) := by
      have h_eq : EqOn (fun x : ℝ => |2 * x - 1| ^ m) (fun x : ℝ => (1 - 2 * x) ^ m) (Ioc 0 (1 / 2)) := by
        intro x hx
        dsimp only
        rw [abs_of_nonpos (by linarith [hx.2]), neg_sub]
      rw [setIntegral_congr_fun measurableSet_Ioc h_eq, ← intervalIntegral.integral_of_le (by norm_num)]
      have h_deriv : ∀ x ∈ Set.uIcc (0 : ℝ) (1 / 2),
          HasDerivAt (fun t : ℝ => -(1 - 2 * t) ^ (m + 1) / (2 * ((m : ℝ) + 1))) ((1 - 2 * x) ^ m) x := by
        intro x _
        have h1 : HasDerivAt (fun t : ℝ => 1 - 2 * t) (-2) x := by
          simpa using ((hasDerivAt_id x).const_mul 2).const_sub 1
        have h2 := (h1.pow (m + 1)).neg.div_const (2 * ((m : ℝ) + 1))
        have hm_pos : (m : ℝ) + 1 ≠ 0 := by positivity
        have h3 : -((m + 1 : ℕ) * (1 - 2 * x) ^ (m + 1 - 1) * -2) / (2 * ((m : ℝ) + 1)) = (1 - 2 * x) ^ m := by
          simp only [Nat.add_sub_cancel]
          push_cast
          field_simp [hm_pos]
        rw [h3] at h2
        exact h2
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h_deriv
        ((by fun_prop : Continuous fun t : ℝ => (1 - 2 * t) ^ m).intervalIntegrable _ _)]
      norm_num
      have hm_pos : (m : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hm_pos]
    have h_part2 : ∫ x in Ioc (1 / 2 : ℝ) 1, |2 * x - 1| ^ m = 1 / (2 * ((m : ℝ) + 1)) := by
      have h_eq : EqOn (fun x : ℝ => |2 * x - 1| ^ m) (fun x : ℝ => (2 * x - 1) ^ m) (Ioc (1 / 2) 1) := by
        intro x hx
        dsimp only
        rw [abs_of_nonneg (by linarith [hx.1])]
      rw [setIntegral_congr_fun measurableSet_Ioc h_eq, ← intervalIntegral.integral_of_le (by norm_num)]
      have h_deriv : ∀ x ∈ Set.uIcc (1 / 2 : ℝ) 1,
          HasDerivAt (fun t : ℝ => (2 * t - 1) ^ (m + 1) / (2 * ((m : ℝ) + 1))) ((2 * x - 1) ^ m) x := by
        intro x _
        have h1 : HasDerivAt (fun t : ℝ => 2 * t - 1) 2 x := by
          simpa using ((hasDerivAt_id x).const_mul 2).sub_const 1
        have h2 := (h1.pow (m + 1)).div_const (2 * ((m : ℝ) + 1))
        have hm_pos : (m : ℝ) + 1 ≠ 0 := by positivity
        have h3 : ((m + 1 : ℕ) * (2 * x - 1) ^ (m + 1 - 1) * 2) / (2 * ((m : ℝ) + 1)) = (2 * x - 1) ^ m := by
          simp only [Nat.add_sub_cancel]
          push_cast
          field_simp [hm_pos]
        rw [h3] at h2
        exact h2
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h_deriv
        ((by fun_prop : Continuous fun t : ℝ => (2 * t - 1) ^ m).intervalIntegrable _ _)]
      norm_num
    rw [h_part1, h_part2]
    have hm_pos : (m : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hm_pos]
    ring
  -- Strict inequality contradiction
  let φ : ℝ → ℝ := fun x => |(2 * x - 1) ^ m * f x|
  let ψ : ℝ → ℝ := fun x => M * |2 * x - 1| ^ m
  have hφ_int : Integrable φ μ := by
    have h1 : Integrable (fun x : ℝ => (2 * x - 1) ^ m * f x) μ := by
      refine hfintegrable.bdd_mul (c := 1) (by fun_prop : Continuous fun x : ℝ => (2 * x - 1) ^ m).aestronglyMeasurable ?_
      rw [ae_restrict_iff' measurableSet_Icc]
      refine Eventually.of_forall fun x ⟨hx0, hx1⟩ => ?_
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith, by linarith⟩)
    exact h1.norm
  have hψ_int : Integrable ψ μ :=
    ((by fun_prop : Continuous ψ).continuousOn.integrableOn_Icc)
  have h_le_ae : φ ≤ᵐ[μ] ψ := by
    filter_upwards [hf_lt_ae] with x hx
    dsimp [φ, ψ]
    rw [abs_mul, abs_pow, mul_comm M]
    exact mul_le_mul_of_nonneg_left hx.le (pow_nonneg (abs_nonneg _) m)
  have h_lt_ae : ∀ᵐ x ∂μ, φ x < ψ x := by
    have h_half_null : μ {1 / 2} = 0 := by
      simp [μ]
    have h_ne_half : ∀ᵐ x ∂μ, x ≠ (1 / 2 : ℝ) := by
      rw [ae_iff]
      simp
    filter_upwards [hf_lt_ae, h_ne_half] with x hx hne
    dsimp [φ, ψ]
    rw [abs_mul, abs_pow, mul_comm M]
    have h_pos : 0 < |2 * x - 1| ^ m := by
      refine pow_pos (abs_pos.mpr ?_) m
      intro h
      apply hne
      linarith
    exact mul_lt_mul_of_pos_left hx h_pos
  have h_int_le : ∫ x, ψ x ∂μ ≤ ∫ x, φ x ∂μ := by
    have hψ_eq : ∫ x, ψ x ∂μ = (2 : ℝ) ^ m := by
      change ∫ x in Icc (0 : ℝ) 1, M * |2 * x - 1| ^ m = (2 : ℝ) ^ m
      rw [integral_const_mul, h_abs_int]
      dsimp [M]
      have hm_pos : (m : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hm_pos]
    have hφ_ge : (2 : ℝ) ^ m ≤ ∫ x, φ x ∂μ := by
      calc (2 : ℝ) ^ m
          = ∫ x, (2 * x - 1) ^ m * f x ∂μ := h_poly_int.symm
        _ ≤ |∫ x, (2 * x - 1) ^ m * f x ∂μ| := le_abs_self _
        _ ≤ ∫ x, φ x ∂μ := by
            simpa [Real.norm_eq_abs, φ] using
              norm_integral_le_integral_norm (fun x => (2 * x - 1) ^ m * f x)
    linarith
  have h_diff_zero : ∫ x, (ψ x - φ x) ∂μ = 0 := by
    have h1 := integral_sub hψ_int hφ_int
    have h2 : ∫ x, φ x ∂μ ≤ ∫ x, ψ x ∂μ := integral_mono_ae hφ_int hψ_int h_le_ae
    linarith
  have h_diff_nonneg : 0 ≤ᵐ[μ] (ψ - φ) := h_le_ae.mono fun x hx => sub_nonneg.mpr hx
  have h_ae_zero : (ψ - φ) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae h_diff_nonneg (hψ_int.sub hφ_int)).mp h_diff_zero
  have h_false_ae : ∀ᵐ x ∂μ, False := by
    filter_upwards [h_lt_ae, h_ae_zero] with x hlt hzero
    change ψ x - φ x = 0 at hzero
    linarith
  have hμ_ne_zero : μ ≠ 0 := by
    intro h0
    have h1 : μ (Icc 0 1) = 0 := by rw [h0]; simp
    have h2 : μ (Icc 0 1) = 1 := by simp [μ]
    rw [h1] at h2
    norm_num at h2
  have : NeZero μ := ⟨hμ_ne_zero⟩
  exact h_false_ae.exists.elim fun _ h => h

end Thsis.Unit89
