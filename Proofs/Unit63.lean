import Statements.PutnamBench.Putnam1969A4

open Matrix Filter Topology Set Nat
open PutnamBench

namespace Thsis.Unit63

private lemma abs_mul_log_le_one {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    |x * Real.log x| ≤ 1 := by
  have hlog_neg : Real.log x < 0 := Real.log_neg hx0 hx1
  have hmul_neg : x * Real.log x < 0 := mul_neg_of_pos_of_neg hx0 hlog_neg
  rw [abs_of_neg hmul_neg]
  have hlog_inv : -Real.log x = Real.log x⁻¹ := (Real.log_inv x).symm
  have hle : Real.log x⁻¹ ≤ x⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hx0)
  have h1 : -(x * Real.log x) = x * Real.log x⁻¹ := by
    rw [← hlog_inv]; ring
  rw [h1]
  have h2 : x * Real.log x⁻¹ ≤ x * (x⁻¹ - 1) := mul_le_mul_of_nonneg_left hle (le_of_lt hx0)
  have h3 : x * (x⁻¹ - 1) = 1 - x := by
    field_simp [ne_of_gt hx0]
  linarith

private lemma tendsto_pow_mul_log_pow_zero (k j : ℕ) :
    Tendsto (fun x : ℝ => x ^ (k + 1) * (Real.log x) ^ j) (𝓝[>] 0) (𝓝 0) := by
  have hbound : ∀ x ∈ Ioo (0 : ℝ) 1,
      ‖x ^ (k + 1) * (Real.log x) ^ j‖ ≤ (2 * ((j : ℝ) + 1)) ^ j * Real.sqrt x := by
    intro x ⟨hx0, hx1⟩
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_pow, abs_of_pos hx0]
    let r : ℝ := 1 / (2 * ((j : ℝ) + 1))
    have hr_pos : 0 < r := by dsimp [r]; positivity
    have hlog_neg : Real.log x < 0 := Real.log_neg hx0 hx1
    have hrpow_pos : 0 < x ^ (-r) := Real.rpow_pos_of_pos hx0 (-r)
    have hlog_rpow : Real.log (x ^ (-r)) = -r * Real.log x := Real.log_rpow hx0 (-r)
    have hle1 : -r * Real.log x ≤ x ^ (-r) := by
      have h := Real.log_le_sub_one_of_pos hrpow_pos
      rw [hlog_rpow] at h
      linarith
    have hlog_abs : |Real.log x| ≤ (2 * ((j : ℝ) + 1)) * x ^ (-r) := by
      rw [abs_of_neg hlog_neg]
      have h := mul_le_mul_of_nonneg_left hle1 (show (0 : ℝ) ≤ 2 * ((j : ℝ) + 1) by positivity)
      have hsimp : 2 * ((j : ℝ) + 1) * (-r * Real.log x) = -Real.log x := by
        dsimp [r]
        field_simp
      linarith
    have hpow_le : |Real.log x| ^ j ≤ ((2 * ((j : ℝ) + 1)) * x ^ (-r)) ^ j :=
      pow_le_pow_left₀ (abs_nonneg _) hlog_abs j
    have hx_pow_le : x ^ (k + 1) ≤ x := by
      have h1 : x ^ k ≤ 1 := pow_le_one₀ (le_of_lt hx0) (le_of_lt hx1)
      calc x ^ (k + 1) = x ^ k * x := pow_succ x k
        _ ≤ 1 * x := mul_le_mul_of_nonneg_right h1 (le_of_lt hx0)
        _ = x := one_mul x
    have hrpow_mul : (x ^ (-r)) ^ j = x ^ (-(j : ℝ) * r) := by
      rw [← Real.rpow_natCast (x ^ (-r)) j, ← Real.rpow_mul (le_of_lt hx0)]
      congr 1
      ring
    have hx_rpow : x * x ^ (-(j : ℝ) * r) ≤ Real.sqrt x := by
      rw [Real.sqrt_eq_rpow]
      have hmul_rpow : x * x ^ (-(j : ℝ) * r) = x ^ ((1 : ℝ) + -(j : ℝ) * r) := by
        rw [Real.rpow_add hx0, Real.rpow_one]
      rw [hmul_rpow]
      refine Real.rpow_le_rpow_of_exponent_ge hx0 (le_of_lt hx1) ?_
      dsimp [r]
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
      have hdiv : (-(j : ℝ) * (1 / (2 * ((j : ℝ) + 1)))) * 2 = -((j : ℝ) / ((j : ℝ) + 1)) := by
        field_simp
      have hfrac : (j : ℝ) / ((j : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith
      linarith
    calc x ^ (k + 1) * |Real.log x| ^ j
        ≤ x * ((2 * ((j : ℝ) + 1)) * x ^ (-r)) ^ j :=
          mul_le_mul hx_pow_le hpow_le (pow_nonneg (abs_nonneg _) j) (le_of_lt hx0)
      _ = (2 * ((j : ℝ) + 1)) ^ j * (x * (x ^ (-r)) ^ j) := by
          rw [mul_pow]; ring
      _ = (2 * ((j : ℝ) + 1)) ^ j * (x * x ^ (-(j : ℝ) * r)) := by
          rw [hrpow_mul]
      _ ≤ (2 * ((j : ℝ) + 1)) ^ j * Real.sqrt x :=
          mul_le_mul_of_nonneg_left hx_rpow (by positivity)
  have hsqrt : Tendsto (fun x : ℝ => (2 * ((j : ℝ) + 1)) ^ j * Real.sqrt x) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun x : ℝ => (2 * ((j : ℝ) + 1)) ^ j * Real.sqrt x) (𝓝 0)
        (𝓝 ((2 * ((j : ℝ) + 1)) ^ j * Real.sqrt 0)) :=
      (Real.continuous_sqrt.const_mul _).continuousAt.tendsto
    simp only [Real.sqrt_zero, mul_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ hsqrt
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with x hx
  exact hbound x hx

private noncomputable def F (k : ℕ) (x : ℝ) : ℝ :=
  x ^ (k + 1) * ∑ j ∈ Finset.range (k + 1),
    (-1 : ℝ) ^ (k - j) * ((k.factorial : ℝ) / ((j.factorial : ℝ) * ((k + 1 : ℝ) ^ (k - j + 1)))) *
      (Real.log x) ^ j

private lemma hasDerivAt_F (k : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (F k) ((x * Real.log x) ^ k) x := by
  let c : ℕ → ℝ := fun j =>
    (-1 : ℝ) ^ (k - j) * ((k.factorial : ℝ) / ((j.factorial : ℝ) * ((k + 1 : ℝ) ^ (k - j + 1))))
  have hF_eq : F k = fun y => ∑ j ∈ Finset.range (k + 1), c j * (y ^ (k + 1) * (Real.log y) ^ j) := by
    ext y
    simp only [F, c, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hF_eq]
  have hterm : ∀ j ∈ Finset.range (k + 1),
      HasDerivAt (fun y => c j * (y ^ (k + 1) * (Real.log y) ^ j))
        (c j * ((k + 1 : ℝ) * x ^ k * (Real.log x) ^ j +
          (j : ℝ) * x ^ k * (Real.log x) ^ (j - 1))) x := by
    intro j _
    have hpow : HasDerivAt (fun y : ℝ => y ^ (k + 1)) ((k + 1 : ℝ) * x ^ k) x := by
      refine (hasDerivAt_pow (k + 1) x).congr_deriv ?_
      simp [Nat.add_sub_cancel]
    have hlog : HasDerivAt (fun y : ℝ => (Real.log y) ^ j)
        ((j : ℝ) * (Real.log x) ^ (j - 1) * x⁻¹) x := by
      refine ((Real.hasDerivAt_log (ne_of_gt hx)).pow j).congr_deriv ?_
      ring
    have hmul := hpow.mul hlog
    refine (hmul.const_mul (c j)).congr_deriv ?_
    have hsimp : x ^ (k + 1) * ((j : ℝ) * (Real.log x) ^ (j - 1) * x⁻¹) =
        (j : ℝ) * x ^ k * (Real.log x) ^ (j - 1) := by
      rw [pow_succ]
      field_simp [ne_of_gt hx]
    rw [hsimp]
  have hsum := HasDerivAt.fun_sum hterm
  refine hsum.congr_deriv ?_
  have hsplit :
      (∑ j ∈ Finset.range (k + 1),
        c j * ((k + 1 : ℝ) * x ^ k * (Real.log x) ^ j +
          (j : ℝ) * x ^ k * (Real.log x) ^ (j - 1))) =
      (∑ j ∈ Finset.range (k + 1), c j * (k + 1 : ℝ) * x ^ k * (Real.log x) ^ j) +
      (∑ j ∈ Finset.range (k + 1), c j * (j : ℝ) * x ^ k * (Real.log x) ^ (j - 1)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hsplit, Finset.sum_range_succ, Finset.sum_range_succ']
  simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero, Nat.add_sub_cancel]
  have hcancel :
      (∑ j ∈ Finset.range k, c j * (k + 1 : ℝ) * x ^ k * (Real.log x) ^ j) +
      (∑ j ∈ Finset.range k, c (j + 1) * ((j + 1 : ℕ) : ℝ) * x ^ k * (Real.log x) ^ j) = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hjk : j < k := Finset.mem_range.mp hj
    have hcoef : c j * (k + 1 : ℝ) + c (j + 1) * ((j + 1 : ℕ) : ℝ) = 0 := by
      dsimp [c]
      have hk_sub : k - j = (k - (j + 1)) + 1 := by omega
      have hfac : ((j + 1).factorial : ℝ) = ((j + 1 : ℕ) : ℝ) * (j.factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hpos1 : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
      have hpos2 : ((k + 1 : ℝ) ^ (k - (j + 1) + 1)) ≠ 0 := by positivity
      have hpos3 : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      rw [hk_sub, hfac, pow_succ (-1 : ℝ), pow_succ (k + 1 : ℝ)]
      field_simp [hpos1, hpos2, hpos3]
      ring
    calc c j * (k + 1 : ℝ) * x ^ k * (Real.log x) ^ j +
          c (j + 1) * ((j + 1 : ℕ) : ℝ) * x ^ k * (Real.log x) ^ j
        = (c j * (k + 1 : ℝ) + c (j + 1) * ((j + 1 : ℕ) : ℝ)) * (x ^ k * (Real.log x) ^ j) := by ring
      _ = 0 := by rw [hcoef, zero_mul]
  have hlast : c k * (k + 1 : ℝ) = 1 := by
    dsimp [c]
    simp only [Nat.sub_self, pow_zero, one_mul, zero_add, pow_one]
    have hpos1 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hpos2 : (k + 1 : ℝ) ≠ 0 := by positivity
    field_simp [hpos1, hpos2]
  have hreorder :
      ((∑ j ∈ Finset.range k, c j * (k + 1 : ℝ) * x ^ k * (Real.log x) ^ j) +
        c k * (k + 1 : ℝ) * x ^ k * (Real.log x) ^ k) +
      (∑ j ∈ Finset.range k, c (j + 1) * ((j + 1 : ℕ) : ℝ) * x ^ k * (Real.log x) ^ j) =
      ((∑ j ∈ Finset.range k, c j * (k + 1 : ℝ) * x ^ k * (Real.log x) ^ j) +
        (∑ j ∈ Finset.range k, c (j + 1) * ((j + 1 : ℕ) : ℝ) * x ^ k * (Real.log x) ^ j)) +
      c k * (k + 1 : ℝ) * x ^ k * (Real.log x) ^ k := by ring
  rw [hreorder, hcancel, zero_add, hlast, one_mul, mul_pow]

private lemma F_one (k : ℕ) :
    F k 1 = (-1 : ℝ) ^ k * (k.factorial : ℝ) / ((k + 1 : ℝ) ^ (k + 1)) := by
  unfold F
  rw [one_pow, one_mul, Finset.sum_range_succ']
  have hzero : ∑ j ∈ Finset.range k,
      (-1 : ℝ) ^ (k - (j + 1)) *
        ((k.factorial : ℝ) / (((j + 1).factorial : ℝ) * ((k + 1 : ℝ) ^ (k - (j + 1) + 1)))) *
        (Real.log 1) ^ (j + 1) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    simp [Real.log_one]
  rw [hzero, zero_add]
  simp [Nat.sub_zero, Nat.factorial_zero]
  ring

private lemma tendsto_F_zero (k : ℕ) : Tendsto (F k) (𝓝[>] 0) (𝓝 0) := by
  have hF_eq : F k = fun x => ∑ j ∈ Finset.range (k + 1),
      ((-1 : ℝ) ^ (k - j) * ((k.factorial : ℝ) / ((j.factorial : ℝ) * ((k + 1 : ℝ) ^ (k - j + 1))))) *
        (x ^ (k + 1) * (Real.log x) ^ j) := by
    ext x
    simp only [F, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hF_eq]
  have h0 : (0 : ℝ) = ∑ _j ∈ Finset.range (k + 1), (0 : ℝ) := by simp
  rw [h0]
  refine tendsto_finset_sum _ fun j _ => ?_
  have h := (tendsto_pow_mul_log_pow_zero k j).const_mul
    ((-1 : ℝ) ^ (k - j) * ((k.factorial : ℝ) / ((j.factorial : ℝ) * ((k + 1 : ℝ) ^ (k - j + 1)))))
  simpa using h

private lemma integral_mul_log_pow_div_fact (k : ℕ) :
    ∫ x in Ioo (0 : ℝ) 1, (x * Real.log x) ^ k / (k.factorial : ℝ) =
      (-1 : ℝ) ^ k / ((k + 1 : ℝ) ^ (k + 1)) := by
  have hI : ∫ x in Ioo (0 : ℝ) 1, (x * Real.log x) ^ k =
      (-1 : ℝ) ^ k * (k.factorial : ℝ) / ((k + 1 : ℝ) ^ (k + 1)) := by
    let a : ℕ → ℝ := fun M => 1 / ((M : ℝ) + 2)
    have ha_pos : ∀ M : ℕ, 0 < a M := fun M => by dsimp [a]; positivity
    have ha_lt : ∀ M : ℕ, a M < 1 := fun M => by
      dsimp [a]
      rw [div_lt_one (by positivity)]
      linarith
    have ha_tendsto : Tendsto a atTop (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall fun M => ha_pos M⟩
      have h1 : Tendsto (fun M : ℕ => ((M : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [a, one_div] using h1
    have hFTC : ∀ M : ℕ,
        ∫ x in Ioo (a M) 1, (x * Real.log x) ^ k = F k 1 - F k (a M) := by
      intro M
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (le_of_lt (ha_lt M))]
      have hderiv : ∀ x ∈ Set.uIcc (a M) 1, HasDerivAt (F k) ((x * Real.log x) ^ k) x := by
        intro x hx
        rw [Set.uIcc_of_le (le_of_lt (ha_lt M))] at hx
        exact hasDerivAt_F k (lt_of_lt_of_le (ha_pos M) hx.1)
      have hcont : ContinuousOn (fun x : ℝ => (x * Real.log x) ^ k) (Set.uIcc (a M) 1) := by
        rw [Set.uIcc_of_le (le_of_lt (ha_lt M))]
        refine ContinuousOn.pow ?_ k
        refine continuousOn_id.mul (Real.continuousOn_log.mono ?_)
        intro x hx
        exact ne_of_gt (lt_of_lt_of_le (ha_pos M) hx.1)
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        hcont.intervalIntegrable
    have hlim_rhs : Tendsto (fun M => F k 1 - F k (a M)) atTop
        (𝓝 ((-1 : ℝ) ^ k * (k.factorial : ℝ) / ((k + 1 : ℝ) ^ (k + 1)))) := by
      have h := (tendsto_F_zero k).comp ha_tendsto
      rw [← F_one]
      have h2 := (tendsto_const_nhds (x := F k 1)).sub h
      simpa using h2
    have hlim_lhs : Tendsto (fun M => ∫ x in Ioo (a M) 1, (x * Real.log x) ^ k) atTop
        (𝓝 (∫ x in Ioo (0 : ℝ) 1, (x * Real.log x) ^ k)) := by
      have hind : ∀ M : ℕ,
          ∫ x in Ioo (a M) 1, (x * Real.log x) ^ k =
          ∫ x in Ioo (0 : ℝ) 1, Set.indicator (Ioo (a M) 1) (fun x => (x * Real.log x) ^ k) x := by
        intro M
        rw [MeasureTheory.integral_indicator measurableSet_Ioo,
          MeasureTheory.Measure.restrict_restrict measurableSet_Ioo]
        have hsub : Ioo (a M) 1 ∩ Ioo (0 : ℝ) 1 = Ioo (a M) 1 :=
          Set.inter_eq_left.mpr (fun x hx => ⟨lt_trans (ha_pos M) hx.1, hx.2⟩)
        rw [hsub]
      simp_rw [hind]
      refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) ?_ ?_ ?_ ?_
      · intro M
        have hmeas : Measurable (fun x : ℝ => (x * Real.log x) ^ k) :=
          (measurable_id.mul Real.measurable_log).pow_const k
        exact (hmeas.indicator measurableSet_Ioo).aestronglyMeasurable
      · exact MeasureTheory.integrable_const (1 : ℝ)
      · intro M
        filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with x hx
        by_cases hxm : x ∈ Ioo (a M) 1
        · rw [Set.indicator_of_mem hxm, Real.norm_eq_abs, abs_pow]
          exact pow_le_one₀ (abs_nonneg _) (abs_mul_log_le_one hx.1 hx.2)
        · rw [Set.indicator_of_notMem hxm, norm_zero]
          norm_num
      · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with x hx
        have hev : ∀ᶠ M : ℕ in atTop, x ∈ Ioo (a M) 1 := by
          have hlt : ∀ᶠ M : ℕ in atTop, a M < x :=
            (tendsto_nhdsWithin_iff.mp ha_tendsto).1.eventually (gt_mem_nhds hx.1)
          filter_upwards [hlt] with M hM
          exact ⟨hM, hx.2⟩
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hev] with M hM
        exact (Set.indicator_of_mem hM (fun x : ℝ => (x * Real.log x) ^ k)).symm
    have heq_fun : (fun M => ∫ x in Ioo (a M) 1, (x * Real.log x) ^ k) =
        (fun M => F k 1 - F k (a M)) := funext hFTC
    rw [heq_fun] at hlim_lhs
    exact tendsto_nhds_unique hlim_lhs hlim_rhs
  rw [MeasureTheory.integral_div, hI]
  have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp [hfac]

/-- Unit 63: PutnamBench.putnam_1969_a4 (Putnam 1969 A4). Prove exactly this statement; do not change it. -/
theorem proof : Tendsto (fun n => ∑ i ∈ Finset.Icc (1 : ℤ) n, (-1)^(i+1)*(i : ℝ)^(-i)) atTop (𝓝 (∫ x in Ioo (0 : ℝ) 1, x^x)) := by
  have hS_nat : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k / ((k + 1 : ℝ) ^ (k + 1)))
      atTop (𝓝 (∫ x in Ioo (0 : ℝ) 1, x ^ x)) := by
    have hsum_eq : ∀ N : ℕ,
        ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k / ((k + 1 : ℝ) ^ (k + 1)) =
        ∫ x in Ioo (0 : ℝ) 1, ∑ k ∈ Finset.range N, (x * Real.log x) ^ k / (k.factorial : ℝ) := by
      intro N
      rw [MeasureTheory.integral_finsetSum]
      · exact Finset.sum_congr rfl fun k _ => (integral_mul_log_pow_div_fact k).symm
      · intro k _
        refine MeasureTheory.Integrable.mono' (MeasureTheory.integrable_const (1 : ℝ)) ?_ ?_
        · exact (((measurable_id.mul Real.measurable_log).pow_const k).div_const _).aestronglyMeasurable
        · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with x hx
          have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
          rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos hfac_pos]
          have h1 : |x * Real.log x| ^ k ≤ 1 :=
            pow_le_one₀ (abs_nonneg _) (abs_mul_log_le_one hx.1 hx.2)
          have h2 : (1 : ℝ) ≤ (k.factorial : ℝ) := by
            exact_mod_cast Nat.factorial_pos k
          exact div_le_one_of_le₀ (le_trans h1 h2) (by positivity)
    simp_rw [hsum_eq]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ => Real.exp 1) ?_ ?_ ?_ ?_
    · intro N
      have hmeas : Measurable (fun x : ℝ => ∑ k ∈ Finset.range N, (x * Real.log x) ^ k / (k.factorial : ℝ)) :=
        Finset.measurable_sum _ fun k _ =>
          ((measurable_id.mul Real.measurable_log).pow_const k).div_const _
      exact hmeas.aestronglyMeasurable
    · exact MeasureTheory.integrable_const (Real.exp 1)
    · intro N
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with x hx
      have hle : |x * Real.log x| ≤ 1 := abs_mul_log_le_one hx.1 hx.2
      calc ‖∑ k ∈ Finset.range N, (x * Real.log x) ^ k / (k.factorial : ℝ)‖
          ≤ ∑ k ∈ Finset.range N, ‖(x * Real.log x) ^ k / (k.factorial : ℝ)‖ := norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.range N, (1 : ℝ) ^ k / (k.factorial : ℝ) := by
            refine Finset.sum_le_sum fun k _ => ?_
            have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
            rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos hfac_pos]
            gcongr
        _ ≤ Real.exp 1 := by
            have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num) N
            simpa using h
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with x hx
      have hxx : x ^ x = Real.exp (x * Real.log x) := by
        rw [Real.rpow_def_of_pos hx.1, mul_comm]
      rw [hxx]
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt (show 0 < ε / 2 by positivity)
      refine ⟨N + 1, fun n hn => ?_⟩
      have hn0 : 0 < n := by omega
      have hb := Real.exp_bound (abs_mul_log_le_one hx.1 hx.2) hn0
      rw [Real.dist_eq, abs_sub_comm]
      have hpow1 : |x * Real.log x| ^ n ≤ 1 :=
        pow_le_one₀ (abs_nonneg _) (abs_mul_log_le_one hx.1 hx.2)
      have hfac_ge : (n : ℝ) ≤ (n.factorial : ℝ) := by
        exact_mod_cast Nat.self_le_factorial n
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn0
      have hbound2 : ((n.succ : ℝ) / ((n.factorial : ℝ) * (n : ℝ))) ≤ 2 / (n : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hn_pos]
        have h1 : (n.succ : ℝ) ≤ 2 * (n : ℝ) := by
          have : n + 1 ≤ 2 * n := by omega
          exact_mod_cast this
        nlinarith
      have hle_n : 2 / (n : ℝ) < ε := by
        have h1 : 1 / ((n : ℝ)) ≤ 1 / ((N : ℝ) + 1) := by
          gcongr
          exact_mod_cast hn
        have h2 : 2 / (n : ℝ) = 2 * (1 / (n : ℝ)) := by ring
        linarith
      calc |Real.exp (x * Real.log x) - ∑ k ∈ Finset.range n, (x * Real.log x) ^ k / (k.factorial : ℝ)|
          ≤ |x * Real.log x| ^ n * ((n.succ : ℝ) / ((n.factorial : ℝ) * (n : ℝ))) := hb
        _ ≤ 1 * (2 / (n : ℝ)) := by
            refine mul_le_mul hpow1 hbound2 (by positivity) (by norm_num)
        _ = 2 / (n : ℝ) := one_mul _
        _ < ε := hle_n
  have hcomp : Tendsto (fun n : ℤ => ∑ k ∈ Finset.range n.toNat, (-1 : ℝ) ^ k / ((k + 1 : ℝ) ^ (k + 1)))
      atTop (𝓝 (∫ x in Ioo (0 : ℝ) 1, x ^ x)) := by
    refine hS_nat.comp ?_
    rw [tendsto_atTop_atTop]
    intro b
    refine ⟨(b : ℤ), fun n hn => ?_⟩
    omega
  refine hcomp.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℤ)] with n hn
  have hIcc : Finset.Icc (1 : ℤ) n = (Finset.range n.toNat).image (fun k : ℕ => (k : ℤ) + 1) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · intro ⟨h1, h2⟩
      refine ⟨(i - 1).toNat, ?_, ?_⟩ <;> omega
    · rintro ⟨k, hk, rfl⟩
      omega
  rw [hIcc, Finset.sum_image (fun a _ b _ h => by exact_mod_cast add_right_cancel h)]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hneg1 : (-1 : ℝ) ^ (((k : ℤ) + 1) + 1) = (-1 : ℝ) ^ k := by
    have h1 : (((k : ℤ) + 1) + 1) = ((k + 2 : ℕ) : ℤ) := by push_cast; ring
    rw [h1, zpow_natCast, pow_add]
    norm_num
  have hpow : (((k + 1 : ℤ) : ℝ)) ^ (-((k : ℤ) + 1)) = ((k + 1 : ℝ) ^ (k + 1))⁻¹ := by
    have h1 : -((k : ℤ) + 1) = -((k + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [h1, _root_.zpow_neg, zpow_natCast]
    push_cast
    rfl
  rw [hneg1, hpow, div_eq_mul_inv]

end Thsis.Unit63
