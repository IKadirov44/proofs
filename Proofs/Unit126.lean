import Statements.PutnamBench.Putnam1979B5

open Set Topology Filter Polynomial MeasureTheory
open PutnamBench

namespace Thsis.Unit126

private lemma volume_tri_le_one (m₁ : ℝ) (hm₁ : 1 ≤ m₁) :
    volume {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.2 + m₁ * p.1 ≤ 1} ≤ 1 := by
  let S : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.2 + m₁ * p.1 ≤ 1}
  have hS_meas : MeasurableSet S := by
    refine MeasurableSet.inter (measurableSet_le measurable_const measurable_fst) ?_
    refine MeasurableSet.inter (measurableSet_le measurable_const measurable_snd) ?_
    exact measurableSet_le (measurable_snd.add (measurable_const.mul measurable_fst)) measurable_const
  change (volume.prod volume) S ≤ 1
  rw [Measure.prod_apply hS_meas]
  have hle : ∀ x : ℝ, volume (Prod.mk x ⁻¹' S) ≤
      (Icc (0 : ℝ) 1).indicator (fun x => ENNReal.ofReal (1 - x)) x := by
    intro x
    by_cases hx0 : 0 ≤ x
    · by_cases hx1 : x ≤ 1
      · rw [Set.indicator_of_mem (Set.mem_Icc.mpr ⟨hx0, hx1⟩)]
        have hsub : Prod.mk x ⁻¹' S ⊆ Icc (0 : ℝ) (1 - x) := by
          intro y hy
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, S] at hy
          refine ⟨hy.2.1, ?_⟩
          have : x ≤ m₁ * x := by nlinarith
          linarith
        calc volume (Prod.mk x ⁻¹' S) ≤ volume (Icc (0 : ℝ) (1 - x)) := measure_mono hsub
          _ = ENNReal.ofReal (1 - x - 0) := Real.volume_Icc
          _ = ENNReal.ofReal (1 - x) := by simp
      · rw [Set.indicator_of_notMem (fun h => hx1 h.2)]
        have hemp : Prod.mk x ⁻¹' S = ∅ := by
          ext y
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, S]
          intro hy
          have : 1 < m₁ * x := by nlinarith
          linarith
        rw [hemp, measure_empty]
    · rw [Set.indicator_of_notMem (fun h => hx0 h.1)]
      have hemp : Prod.mk x ⁻¹' S = ∅ := by
        ext y
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, S]
        intro hy
        exact hx0 hy.1
      rw [hemp, measure_empty]
  calc (∫⁻ x, volume (Prod.mk x ⁻¹' S))
      ≤ ∫⁻ x, (Icc (0 : ℝ) 1).indicator (fun x => ENNReal.ofReal (1 - x)) x := lintegral_mono hle
    _ = ∫⁻ x in Icc (0 : ℝ) 1, ENNReal.ofReal (1 - x) :=
        lintegral_indicator (f := fun x => ENNReal.ofReal (1 - x)) measurableSet_Icc
    _ ≤ ∫⁻ _x in Icc (0 : ℝ) 1, (1 : ENNReal) := by
        refine setLIntegral_mono' measurableSet_Icc (fun x hx => ?_)
        rw [ENNReal.ofReal_le_one]
        linarith [hx.1]
    _ = 1 := by
        rw [setLIntegral_const, Real.volume_Icc]
        norm_num

private lemma lintegral_linear_Icc (a b c d : ℝ) (hcd : c ≤ d)
    (hnonneg : ∀ x ∈ Icc c d, 0 ≤ a * x + b) :
    ∫⁻ x in Icc c d, ENNReal.ofReal (a * x + b) =
      ENNReal.ofReal (a * (d ^ 2 - c ^ 2) / 2 + b * (d - c)) := by
  have hint_eq : ∫ x in c..d, (a * x + b) = a * (d ^ 2 - c ^ 2) / 2 + b * (d - c) := by
    rw [intervalIntegral.integral_add
        (Continuous.intervalIntegrable (by fun_prop) c d)
        (Continuous.intervalIntegrable (by fun_prop) c d)]
    rw [intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [← hint_eq]
  have h1 : ∫ x in c..d, (a * x + b) = ∫ x in Icc c d, (a * x + b) := by
    rw [intervalIntegral.integral_of_le hcd, MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← MeasureTheory.integral_Icc_eq_integral_Ioo]
  rw [h1]
  have hint_able : IntegrableOn (fun x => a * x + b) (Icc c d) volume :=
    (Continuous.continuousOn (by fun_prop)).integrableOn_Icc
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_able
      (ae_restrict_of_forall_mem measurableSet_Icc hnonneg)]

private lemma volume_quad_region_le_one (m₁ m₄ : ℝ) (hm₁ : 0 < m₁) (hm₁_le : m₁ ≤ 1)
    (hm₄ : 0 < m₄) (hle : m₄ ≤ m₁) :
    volume {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.2 + m₁ * p.1 ≤ 1 ∧ p.1 - m₄ * p.2 ≤ 1} ≤ 1 := by
  let S : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.2 + m₁ * p.1 ≤ 1 ∧ p.1 - m₄ * p.2 ≤ 1}
  have hS_meas : MeasurableSet S := by
    refine MeasurableSet.inter (measurableSet_le measurable_const measurable_fst) ?_
    refine MeasurableSet.inter (measurableSet_le measurable_const measurable_snd) ?_
    refine MeasurableSet.inter
      (measurableSet_le (measurable_snd.add (measurable_const.mul measurable_fst)) measurable_const) ?_
    exact measurableSet_le (measurable_fst.sub (measurable_const.mul measurable_snd)) measurable_const
  let xstar : ℝ := (1 + m₄) / (1 + m₁ * m₄)
  have hxstar_ge1 : 1 ≤ xstar := by
    dsimp only [xstar]
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  change (volume.prod volume) S ≤ 1
  rw [Measure.prod_apply hS_meas]
  have hle_fun : ∀ x : ℝ, volume (Prod.mk x ⁻¹' S) ≤
      (Icc (0 : ℝ) 1).indicator (fun x => ENNReal.ofReal (-m₁ * x + 1)) x +
      (Icc 1 xstar).indicator (fun x => ENNReal.ofReal (-(m₁ + 1 / m₄) * x + (1 + 1 / m₄))) x := by
    intro x
    by_cases hx0 : 0 ≤ x
    · by_cases hx1 : x ≤ 1
      · rw [Set.indicator_of_mem (Set.mem_Icc.mpr ⟨hx0, hx1⟩)]
        have hsub : Prod.mk x ⁻¹' S ⊆ Icc (0 : ℝ) (-m₁ * x + 1) := by
          intro y hy
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, S] at hy
          exact ⟨hy.2.1, by linarith⟩
        calc volume (Prod.mk x ⁻¹' S) ≤ volume (Icc (0 : ℝ) (-m₁ * x + 1)) := measure_mono hsub
          _ = ENNReal.ofReal (-m₁ * x + 1 - 0) := Real.volume_Icc
          _ ≤ ENNReal.ofReal (-m₁ * x + 1) + _ := by simp
      · have hx1' : 1 < x := lt_of_not_ge hx1
        rw [Set.indicator_of_notMem (fun h => hx1 h.2), zero_add]
        by_cases hxs : x ≤ xstar
        · rw [Set.indicator_of_mem (Set.mem_Icc.mpr ⟨hx1'.le, hxs⟩)]
          have hsub : Prod.mk x ⁻¹' S ⊆ Icc ((x - 1) / m₄) (1 - m₁ * x) := by
            intro y hy
            simp only [Set.mem_preimage, Set.mem_ofPred_eq, S] at hy
            refine ⟨?_, by linarith⟩
            rw [div_le_iff₀ hm₄]
            linarith
          calc volume (Prod.mk x ⁻¹' S) ≤ volume (Icc ((x - 1) / m₄) (1 - m₁ * x)) := measure_mono hsub
            _ = ENNReal.ofReal ((1 - m₁ * x) - (x - 1) / m₄) := Real.volume_Icc
            _ = ENNReal.ofReal (-(m₁ + 1 / m₄) * x + (1 + 1 / m₄)) := by
                congr 1; field_simp [hm₄.ne']; ring
        · rw [Set.indicator_of_notMem (fun h => hxs h.2)]
          have hemp : Prod.mk x ⁻¹' S = ∅ := by
            ext y
            simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, S]
            intro hy
            have h1 : x - 1 ≤ m₄ * y := by linarith
            have h2 : m₄ * y ≤ m₄ * (1 - m₁ * x) := mul_le_mul_of_nonneg_left (by linarith) hm₄.le
            have h3 : x * (1 + m₁ * m₄) ≤ 1 + m₄ := by linarith
            have h4 : x ≤ xstar := (le_div_iff₀ (by positivity)).mpr h3
            exact hxs h4
          rw [hemp, measure_empty]
    · rw [Set.indicator_of_notMem (fun h => hx0 h.1),
          Set.indicator_of_notMem (fun h => hx0 (le_trans zero_le_one h.1)), add_zero]
      have hemp : Prod.mk x ⁻¹' S = ∅ := by
        ext y
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, S]
        intro hy
        exact hx0 hy.1
      rw [hemp, measure_empty]
  have h1 : ∫⁻ x in Icc (0 : ℝ) 1, ENNReal.ofReal (-m₁ * x + 1) = ENNReal.ofReal (1 - m₁ / 2) := by
    rw [lintegral_linear_Icc (-m₁) 1 0 1 zero_le_one (fun x hx => by nlinarith [hx.1, hx.2])]
    congr 1; ring
  have h2 : ∫⁻ x in Icc 1 xstar, ENNReal.ofReal (-(m₁ + 1 / m₄) * x + (1 + 1 / m₄)) =
      ENNReal.ofReal ((m₄ * (1 - m₁) ^ 2) / (2 * (1 + m₁ * m₄))) := by
    have hnonneg : ∀ x ∈ Icc 1 xstar, 0 ≤ -(m₁ + 1 / m₄) * x + (1 + 1 / m₄) := by
      intro x hx
      have h3 : x * (1 + m₁ * m₄) ≤ 1 + m₄ := (le_div_iff₀ (by positivity)).mp hx.2
      have : x * (1 + m₁ * m₄) = m₄ * ((m₁ + 1 / m₄) * x) := by field_simp [hm₄.ne']; ring
      have h4 : m₄ * ((m₁ + 1 / m₄) * x) ≤ m₄ * (1 + 1 / m₄) := by
        have : m₄ * (1 + 1 / m₄) = 1 + m₄ := by field_simp [hm₄.ne']; ring
        linarith
      have h5 : (m₁ + 1 / m₄) * x ≤ 1 + 1 / m₄ := le_of_mul_le_mul_left h4 hm₄
      linarith
    rw [lintegral_linear_Icc (-(m₁ + 1 / m₄)) (1 + 1 / m₄) 1 xstar hxstar_ge1 hnonneg]
    congr 1
    dsimp only [xstar]
    field_simp [hm₄.ne', (by positivity : (1 + m₁ * m₄) ≠ 0)]
    ring
  calc (∫⁻ x, volume (Prod.mk x ⁻¹' S))
      ≤ ∫⁻ x, ((Icc (0 : ℝ) 1).indicator (fun x => ENNReal.ofReal (-m₁ * x + 1)) x +
          (Icc 1 xstar).indicator (fun x => ENNReal.ofReal (-(m₁ + 1 / m₄) * x + (1 + 1 / m₄))) x) :=
        lintegral_mono hle_fun
    _ = (∫⁻ x in Icc (0 : ℝ) 1, ENNReal.ofReal (-m₁ * x + 1)) +
          (∫⁻ x in Icc 1 xstar, ENNReal.ofReal (-(m₁ + 1 / m₄) * x + (1 + 1 / m₄))) := by
        rw [lintegral_add_left]
        · rw [lintegral_indicator (f := fun x => ENNReal.ofReal (-m₁ * x + 1)) measurableSet_Icc,
              lintegral_indicator (f := fun x => ENNReal.ofReal (-(m₁ + 1 / m₄) * x + (1 + 1 / m₄))) measurableSet_Icc]
        · exact (measurable_const.mul measurable_id |>.add measurable_const).ennreal_ofReal.indicator measurableSet_Icc
    _ = ENNReal.ofReal (1 - m₁ / 2) + ENNReal.ofReal ((m₄ * (1 - m₁) ^ 2) / (2 * (1 + m₁ * m₄))) := by
        rw [h1, h2]
    _ = ENNReal.ofReal (1 - m₁ / 2 + (m₄ * (1 - m₁) ^ 2) / (2 * (1 + m₁ * m₄))) := by
        rw [ENNReal.ofReal_add (by linarith) (by positivity)]
    _ ≤ ENNReal.ofReal 1 := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hsq : (1 - m₁) ^ 2 ≤ 1 := by nlinarith
        have hnum : m₄ * (1 - m₁) ^ 2 ≤ m₄ * 1 := mul_le_mul_of_nonneg_left hsq hm₄.le
        have hden : 2 ≤ 2 * (1 + m₁ * m₄) := by nlinarith
        have hfrac : m₄ * (1 - m₁) ^ 2 / (2 * (1 + m₁ * m₄)) ≤ m₄ / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
        linarith
    _ = 1 := ENNReal.ofReal_one

private lemma hahn_banach_sep (C : Set (ℝ × ℝ)) (hconv : Convex ℝ C) (hclosed : IsClosed C)
    (h0 : (0, 0) ∈ C) (v : ℝ × ℝ) (hv : v ∉ C) :
    ∃ a b : ℝ, a * v.1 + b * v.2 = 1 ∧ ∀ p ∈ C, a * p.1 + b * p.2 < 1 := by
  obtain ⟨L, u, hLv, hLC⟩ := geometric_hahn_banach_point_closed hconv hclosed hv
  have hu_neg : u < 0 := by
    have h0' := hLC (0, 0) h0
    change u < L 0 at h0'
    rw [map_zero] at h0'
    exact h0'
  have hLv_neg : L v < 0 := lt_trans hLv hu_neg
  let a := L (1, 0) / L v
  let b := L (0, 1) / L v
  have hL_eq : ∀ p : ℝ × ℝ, a * p.1 + b * p.2 = L p / L v := by
    intro ⟨x, y⟩
    have hp : (x, y) = x • (1, 0) + y • (0, 1) := by ext <;> simp
    conv_rhs => rw [hp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    dsimp only [a, b]
    ring
  refine ⟨a, b, ?_, ?_⟩
  · rw [hL_eq v, div_self hLv_neg.ne]
  · intro p hp
    rw [hL_eq p, div_lt_one_of_neg hLv_neg]
    exact lt_trans hLv (hLC p hp)

private noncomputable def neg_x_eqv : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) :=
  (MeasurableEquiv.neg ℝ).prodCongr (MeasurableEquiv.refl ℝ)

private lemma neg_x_eqv_apply (p : ℝ × ℝ) : neg_x_eqv p = (-p.1, p.2) := rfl

private lemma neg_x_eqv_mp : MeasurePreserving neg_x_eqv volume volume :=
  (Measure.measurePreserving_neg volume).prod (MeasurePreserving.id volume)

private noncomputable def rot90_eqv : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) :=
  ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.neg ℝ)).trans (MeasurableEquiv.prodComm)

private lemma rot90_eqv_apply (p : ℝ × ℝ) : rot90_eqv p = (-p.2, p.1) := rfl

private lemma rot90_eqv_mp : MeasurePreserving rot90_eqv volume volume :=
  (Measure.measurePreserving_swap).comp
    ((MeasurePreserving.id volume).prod (Measure.measurePreserving_neg volume))

private lemma volume_preimage_eq {e : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ)}
    (he : MeasurePreserving e volume volume) (S : Set (ℝ × ℝ)) :
    volume (e ⁻¹' S) = volume S :=
  he.measure_preimage_emb e.measurableEmbedding S

private lemma cyclic_volume_le_one (C : Set (ℝ × ℝ))
    (hC : IsClosed C ∧ Convex ℝ C ∧ (0, 0) ∈ C)
    (h01 : (0, 1) ∉ C) (hm10 : (-1, 0) ∉ C) (h0m1 : (0, -1) ∉ C) (h10 : (1, 0) ∉ C)
    (heq : volume (C ∩ {p : ℝ × ℝ | p.1 ≥ 0 ∧ p.2 ≥ 0}) =
           volume (C ∩ {p : ℝ × ℝ | p.1 ≥ 0 ∧ p.2 ≤ 0}) ∧
           volume (C ∩ {p : ℝ × ℝ | p.1 ≥ 0 ∧ p.2 ≤ 0}) =
           volume (C ∩ {p : ℝ × ℝ | p.1 ≤ 0 ∧ p.2 ≥ 0}) ∧
           volume (C ∩ {p : ℝ × ℝ | p.1 ≤ 0 ∧ p.2 ≥ 0}) =
           volume (C ∩ {p : ℝ × ℝ | p.1 ≤ 0 ∧ p.2 ≤ 0}))
    (hp1 : ∃ p ∈ C, 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ 1 < p.1)
    (hp2 : ∃ p ∈ C, p.1 ≤ 0 ∧ 0 ≤ p.2 ∧ 1 < p.2)
    (hp3 : ∃ p ∈ C, p.1 ≤ 0 ∧ p.2 ≤ 0 ∧ p.1 < -1)
    (hp4 : ∃ p ∈ C, 0 ≤ p.1 ∧ p.2 ≤ 0 ∧ p.2 < -1) :
    volume (C ∩ {p : ℝ × ℝ | p.1 ≥ 0 ∧ p.2 ≥ 0}) ≤ 1 := by
  obtain ⟨m₁, b₁, hb₁, hL1⟩ := hahn_banach_sep C hC.2.1 hC.1 hC.2.2 (0, 1) h01
  simp only [mul_zero, zero_add, mul_one] at hb₁; subst hb₁
  obtain ⟨a₂, m₂, ha₂, hL2⟩ := hahn_banach_sep C hC.2.1 hC.1 hC.2.2 (-1, 0) hm10
  simp only [mul_neg, mul_one, mul_zero, add_zero] at ha₂
  have ha₂' : a₂ = -1 := by linarith
  subst ha₂'
  obtain ⟨m₃', b₃, hb₃, hL3⟩ := hahn_banach_sep C hC.2.1 hC.1 hC.2.2 (0, -1) h0m1
  simp only [mul_zero, zero_add, mul_neg, mul_one] at hb₃
  have hb₃' : b₃ = -1 := by linarith
  subst hb₃'
  obtain ⟨a₄, m₄', ha₄, hL4⟩ := hahn_banach_sep C hC.2.1 hC.1 hC.2.2 (1, 0) h10
  simp only [mul_one, mul_zero, add_zero] at ha₄; subst ha₄
  let m₃ := -m₃'
  let m₄ := -m₄'
  have hm₁_pos : 0 < m₁ := by
    obtain ⟨p, hpC, hx, _, hy⟩ := hp2
    have := hL1 p hpC
    nlinarith
  have hm₂_pos : 0 < m₂ := by
    obtain ⟨p, hpC, _, hy, hx⟩ := hp3
    have := hL2 p hpC
    nlinarith
  have hm₃_pos : 0 < m₃ := by
    obtain ⟨p, hpC, hx, _, hy⟩ := hp4
    have := hL3 p hpC
    dsimp only [m₃]
    nlinarith
  have hm₄_pos : 0 < m₄ := by
    obtain ⟨p, hpC, _, hy, hx⟩ := hp1
    have := hL4 p hpC
    dsimp only [m₄]
    nlinarith
  have hnot_cyc : m₄ ≤ m₁ ∨ m₁ ≤ m₂ ∨ m₂ ≤ m₃ ∨ m₃ ≤ m₄ := by
    by_contra h
    push Not at h
    linarith
  have hQ1_le : ∀ (c₁ c₄ : ℝ), 0 < c₁ → 0 < c₄ → c₄ ≤ c₁ →
      (∀ p ∈ C, c₁ * p.1 + 1 * p.2 < 1) →
      (∀ p ∈ C, 1 * p.1 - c₄ * p.2 < 1) →
      volume (C ∩ {p : ℝ × ℝ | p.1 ≥ 0 ∧ p.2 ≥ 0}) ≤ 1 := by
    intro c₁ c₄ hc₁ hc₄ hle hA hB
    by_cases hc₁_ge : 1 ≤ c₁
    · refine (measure_mono ?_).trans (volume_tri_le_one c₁ hc₁_ge)
      intro p ⟨hpC, hx, hy⟩
      exact ⟨hx, hy, (by linarith [hA p hpC])⟩
    · refine (measure_mono ?_).trans (volume_quad_region_le_one c₁ c₄ hc₁ (le_of_not_ge hc₁_ge) hc₄ hle)
      intro p ⟨hpC, hx, hy⟩
      exact ⟨hx, hy, (by linarith [hA p hpC]), (by linarith [hB p hpC])⟩
  rcases hnot_cyc with h41 | h12 | h23 | h34
  · exact hQ1_le m₁ m₄ hm₁_pos hm₄_pos h41 hL1 (fun p hp => by dsimp [m₄]; linarith [hL4 p hp])
  · rw [heq.1, heq.2.1]
    have hpre : volume (C ∩ {p : ℝ × ℝ | p.1 ≤ 0 ∧ p.2 ≥ 0}) =
        volume (rot90_eqv ⁻¹' (C ∩ {p : ℝ × ℝ | p.1 ≤ 0 ∧ p.2 ≥ 0})) :=
      (volume_preimage_eq rot90_eqv_mp _).symm
    rw [hpre]
    have hsub : rot90_eqv ⁻¹' (C ∩ {p : ℝ × ℝ | p.1 ≤ 0 ∧ p.2 ≥ 0}) ⊆
        if 1 ≤ m₂ then {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.2 + m₂ * p.1 ≤ 1}
        else {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.2 + m₂ * p.1 ≤ 1 ∧ p.1 - m₁ * p.2 ≤ 1} := by
      intro ⟨x, y⟩ ⟨hCrot, hx_rot, hy_rot⟩
      rw [rot90_eqv_apply] at hCrot hx_rot hy_rot
      have hx : 0 ≤ x := hy_rot
      have hy : 0 ≤ y := by linarith
      have hA := hL2 (-y, x) hCrot
      have hB := hL1 (-y, x) hCrot
      split_ifs
      · exact ⟨hx, hy, by linarith⟩
      · exact ⟨hx, hy, by linarith, by linarith⟩
    refine (measure_mono hsub).trans ?_
    split_ifs with hm₂_ge
    · exact volume_tri_le_one m₂ hm₂_ge
    · exact volume_quad_region_le_one m₂ m₁ hm₂_pos (le_of_not_ge hm₂_ge) hm₁_pos h12
  · rw [heq.1, heq.2.1, heq.2.2]
    let rot180 : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) := rot90_eqv.trans rot90_eqv
    have hmp180 : MeasurePreserving rot180 volume volume := rot90_eqv_mp.comp rot90_eqv_mp
    rw [← volume_preimage_eq hmp180]
    have hsub : rot180 ⁻¹' (C ∩ {p : ℝ × ℝ | p.1 ≤ 0 ∧ p.2 ≤ 0}) ⊆
        if 1 ≤ m₃ then {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.2 + m₃ * p.1 ≤ 1}
        else {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.2 + m₃ * p.1 ≤ 1 ∧ p.1 - m₂ * p.2 ≤ 1} := by
      intro ⟨x, y⟩ ⟨hCrot, hx_rot, hy_rot⟩
      have h180 : rot180 (x, y) = (-x, -y) := by
        dsimp [rot180]
        change rot90_eqv (rot90_eqv (x, y)) = (-x, -y)
        rw [rot90_eqv_apply, rot90_eqv_apply]
      change rot180 (x, y) ∈ C at hCrot
      rw [h180] at hCrot hx_rot hy_rot
      have hx : 0 ≤ x := by linarith
      have hy : 0 ≤ y := by linarith
      have hA := hL3 (-x, -y) hCrot
      have hB := hL2 (-x, -y) hCrot
      dsimp only [m₃] at *
      split_ifs
      · exact ⟨hx, hy, by linarith⟩
      · exact ⟨hx, hy, by linarith, by linarith⟩
    refine (measure_mono hsub).trans ?_
    split_ifs with hm₃_ge
    · exact volume_tri_le_one m₃ hm₃_ge
    · exact volume_quad_region_le_one m₃ m₂ hm₃_pos (le_of_not_ge hm₃_ge) hm₂_pos h23
  · rw [heq.1]
    let rot270 : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) := (rot90_eqv.trans rot90_eqv).trans rot90_eqv
    have hmp270 : MeasurePreserving rot270 volume volume :=
      rot90_eqv_mp.comp (rot90_eqv_mp.comp rot90_eqv_mp)
    rw [← volume_preimage_eq hmp270]
    have hsub : rot270 ⁻¹' (C ∩ {p : ℝ × ℝ | p.1 ≥ 0 ∧ p.2 ≤ 0}) ⊆
        if 1 ≤ m₄ then {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.2 + m₄ * p.1 ≤ 1}
        else {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.2 + m₄ * p.1 ≤ 1 ∧ p.1 - m₃ * p.2 ≤ 1} := by
      intro ⟨x, y⟩ ⟨hCrot, hx_rot, hy_rot⟩
      have h270 : rot270 (x, y) = (y, -x) := by
        dsimp [rot270]
        change rot90_eqv (rot90_eqv (rot90_eqv (x, y))) = (y, -x)
        rw [rot90_eqv_apply, rot90_eqv_apply, rot90_eqv_apply]
        simp
      change rot270 (x, y) ∈ C at hCrot
      rw [h270] at hCrot hx_rot hy_rot
      have hx : 0 ≤ x := by linarith
      have hy : 0 ≤ y := hx_rot
      have hA := hL4 (y, -x) hCrot
      have hB := hL3 (y, -x) hCrot
      dsimp only [m₃, m₄] at *
      split_ifs
      · exact ⟨hx, hy, by linarith⟩
      · exact ⟨hx, hy, by linarith, by linarith⟩
    refine (measure_mono hsub).trans ?_
    split_ifs with hm₄_ge
    · exact volume_tri_le_one m₄ hm₄_ge
    · exact volume_quad_region_le_one m₄ m₃ hm₄_pos (le_of_not_ge hm₄_ge) hm₃_pos h34

private lemma not_both_y_ge_one (C : Set (ℝ × ℝ)) (hconv : Convex ℝ C) (h0 : (0, 0) ∈ C)
    (h01 : (0, 1) ∉ C) {p q : ℝ × ℝ} (hp : p ∈ C) (hq : q ∈ C)
    (hp_x : 0 ≤ p.1) (hq_x : q.1 ≤ 0) (hp_y : 1 ≤ p.2) (hq_y : 1 ≤ q.2) : False := by
  have hden : 0 ≤ p.1 - q.1 := by linarith
  rcases eq_or_lt_of_le hden with h0eq | hpos
  · have hp0 : p.1 = 0 := by linarith
    have hseg : (0, 1) ∈ segment ℝ (0, 0) p := by
      refine ⟨1 - 1 / p.2, 1 / p.2, ?_, ?_, ?_, ?_⟩
      · have : 1 / p.2 ≤ 1 := div_le_one_of_le₀ hp_y (by linarith)
        linarith
      · positivity
      · ring
      · ext <;> simp [hp0, (by linarith : p.2 ≠ 0)]
    exact h01 (hconv.segment_subset h0 hp hseg)
  · let t := p.1 / (p.1 - q.1)
    have ht0 : 0 ≤ t := div_nonneg hp_x hpos.le
    have ht1 : t ≤ 1 := div_le_one_of_le₀ (by linarith) hpos.le
    have hmid : (1 - t) • p + t • q ∈ C := hconv hp hq (by linarith) ht0 (by ring)
    have hmid_x : ((1 - t) • p + t • q).1 = 0 := by
      dsimp only [t]
      simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul]
      field_simp [hpos.ne']
      ring
    have hmid_y : 1 ≤ ((1 - t) • p + t • q).2 := by
      have h1 : (1 - t) * 1 + t * 1 ≤ (1 - t) * p.2 + t * q.2 :=
        add_le_add (mul_le_mul_of_nonneg_left hp_y (by linarith)) (mul_le_mul_of_nonneg_left hq_y ht0)
      simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul]
      linarith
    have hseg : (0, 1) ∈ segment ℝ (0, 0) ((1 - t) • p + t • q) := by
      let s := 1 / ((1 - t) • p + t • q).2
      refine ⟨1 - s, s, ?_, ?_, ?_, ?_⟩
      · have : s ≤ 1 := div_le_one_of_le₀ hmid_y (by linarith)
        linarith
      · dsimp only [s]; positivity
      · ring
      · ext
        · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_zero, zero_add]
          have hmx : (1 - t) * p.1 + t * q.1 = 0 := hmid_x
          rw [hmx, mul_zero]
        · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_zero, zero_add]
          dsimp only [s]
          exact one_div_mul_cancel (by linarith : ((1 - t) • p + t • q).2 ≠ 0)
    exact h01 (hconv.segment_subset h0 hmid hseg)

/-- Unit 126: PutnamBench.putnam_1979_b5 (Putnam 1979 B5). Prove exactly this statement; do not change it. -/
theorem proof (C : Set (ℝ × ℝ))
(hC : IsClosed C ∧ Convex ℝ C ∧ (0,0) ∈ C)
(hCnint : ∀ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) → ((a : ℝ), (b : ℝ)) ∉ C)
(hCeven : volume (C ∩ {p : ℝ × ℝ | p.1 ≥ 0 ∧ p.2 ≥ 0}) = volume (C ∩ {p : ℝ × ℝ | p.1 ≥ 0 ∧ p.2 ≤ 0}) ∧ volume (C ∩ {p : ℝ × ℝ | p.1 ≥ 0 ∧ p.2 ≤ 0}) = volume (C ∩ {p : ℝ × ℝ | p.1 ≤ 0 ∧ p.2 ≥ 0}) ∧ volume (C ∩ {p : ℝ × ℝ | p.1 ≤ 0 ∧ p.2 ≥ 0}) = volume (C ∩ {p : ℝ × ℝ | p.1 ≤ 0 ∧ p.2 ≤ 0}))
: volume C ≤ 4 := by
  let Q₁ := C ∩ {p : ℝ × ℝ | p.1 ≥ 0 ∧ p.2 ≥ 0}
  let Q₂ := C ∩ {p : ℝ × ℝ | p.1 ≤ 0 ∧ p.2 ≥ 0}
  let Q₃ := C ∩ {p : ℝ × ℝ | p.1 ≤ 0 ∧ p.2 ≤ 0}
  let Q₄ := C ∩ {p : ℝ × ℝ | p.1 ≥ 0 ∧ p.2 ≤ 0}
  have hC_sub : C ⊆ Q₁ ∪ Q₂ ∪ Q₃ ∪ Q₄ := by
    intro ⟨x, y⟩ hp
    rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
    · left; left; left; exact ⟨hp, hx, hy⟩
    · right; exact ⟨hp, hx, hy⟩
    · left; left; right; exact ⟨hp, hx, hy⟩
    · left; right; exact ⟨hp, hx, hy⟩
  have hvol_le : volume C ≤ volume Q₁ + volume Q₂ + volume Q₃ + volume Q₄ := by
    calc volume C ≤ volume (Q₁ ∪ Q₂ ∪ Q₃ ∪ Q₄) := measure_mono hC_sub
      _ ≤ volume (Q₁ ∪ Q₂ ∪ Q₃) + volume Q₄ := measure_union_le _ _
      _ ≤ (volume (Q₁ ∪ Q₂) + volume Q₃) + volume Q₄ := by gcongr; exact measure_union_le _ _
      _ ≤ ((volume Q₁ + volume Q₂) + volume Q₃) + volume Q₄ := by gcongr; exact measure_union_le _ _
  have hQ_eq : volume Q₁ = volume Q₄ ∧ volume Q₄ = volume Q₂ ∧ volume Q₂ = volume Q₃ := hCeven
  have hsum4 : volume Q₁ + volume Q₂ + volume Q₃ + volume Q₄ = 4 * volume Q₁ := by
    rw [← hQ_eq.2.2, ← hQ_eq.2.1, ← hQ_eq.1]
    ring
  rw [hsum4] at hvol_le
  by_contra hgt
  push Not at hgt
  have hQ1_gt1 : 1 < volume Q₁ := by
    by_contra hle
    push Not at hle
    have : 4 * volume Q₁ ≤ 4 * 1 := mul_le_mul_of_nonneg_left hle (by norm_num)
    have : volume C ≤ 4 := hvol_le.trans (by simpa using this)
    exact (not_lt_of_ge this) hgt
  have hQ2_gt1 : 1 < volume Q₂ := by rw [← hQ_eq.2.1, ← hQ_eq.1]; exact hQ1_gt1
  have hQ3_gt1 : 1 < volume Q₃ := by rw [← hQ_eq.2.2, ← hQ_eq.2.1, ← hQ_eq.1]; exact hQ1_gt1
  have hQ4_gt1 : 1 < volume Q₄ := by rw [← hQ_eq.1]; exact hQ1_gt1
  have hnot_sub1 : ¬ (Q₁ ⊆ Icc 0 1 ×ˢ Icc 0 1) := by
    intro hsub
    have h1 : volume (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) = 1 := by
      change (volume.prod volume) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) = 1
      rw [Measure.prod_prod, Real.volume_Icc]
      norm_num
    exact (not_lt_of_ge ((measure_mono hsub).trans h1.le)) hQ1_gt1
  have hnot_sub2 : ¬ (Q₂ ⊆ Icc (-1) 0 ×ˢ Icc 0 1) := by
    intro hsub
    have h1 : volume (Icc (-1 : ℝ) 0 ×ˢ Icc (0 : ℝ) 1) = 1 := by
      change (volume.prod volume) (Icc (-1 : ℝ) 0 ×ˢ Icc (0 : ℝ) 1) = 1
      rw [Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
      norm_num
    exact (not_lt_of_ge ((measure_mono hsub).trans h1.le)) hQ2_gt1
  have hnot_sub3 : ¬ (Q₃ ⊆ Icc (-1) 0 ×ˢ Icc (-1) 0) := by
    intro hsub
    have h1 : volume (Icc (-1 : ℝ) 0 ×ˢ Icc (-1 : ℝ) 0) = 1 := by
      change (volume.prod volume) (Icc (-1 : ℝ) 0 ×ˢ Icc (-1 : ℝ) 0) = 1
      rw [Measure.prod_prod, Real.volume_Icc]
      norm_num
    exact (not_lt_of_ge ((measure_mono hsub).trans h1.le)) hQ3_gt1
  have hnot_sub4 : ¬ (Q₄ ⊆ Icc 0 1 ×ˢ Icc (-1) 0) := by
    intro hsub
    have h1 : volume (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 0) = 1 := by
      change (volume.prod volume) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 0) = 1
      rw [Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
      norm_num
    exact (not_lt_of_ge ((measure_mono hsub).trans h1.le)) hQ4_gt1
  have h01 : (0, 1) ∉ C := by simpa using hCnint 0 1 (Or.inr one_ne_zero)
  have hm10 : (-1, 0) ∉ C := by simpa using hCnint (-1) 0 (Or.inl (by norm_num))
  have h0m1 : (0, -1) ∉ C := by simpa using hCnint 0 (-1) (Or.inr (by norm_num))
  have h10 : (1, 0) ∉ C := by simpa using hCnint 1 0 (Or.inl one_ne_zero)
  have hex1 : (∃ p ∈ C, 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ 1 < p.1) ∨ (∃ p ∈ C, 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ 1 < p.2) := by
    rw [Set.not_subset] at hnot_sub1
    obtain ⟨⟨x, y⟩, ⟨hpC, hx, hy⟩, hnotin⟩ := hnot_sub1
    simp only [Set.mem_prod, Set.mem_Icc, not_and, not_le] at hnotin
    by_cases hx1 : x ≤ 1
    · right; exact ⟨(x, y), hpC, hx, hy, hnotin ⟨hx, hx1⟩ hy⟩
    · left; exact ⟨(x, y), hpC, hx, hy, lt_of_not_ge hx1⟩
  have hex2 : (∃ p ∈ C, p.1 ≤ 0 ∧ 0 ≤ p.2 ∧ p.1 < -1) ∨ (∃ p ∈ C, p.1 ≤ 0 ∧ 0 ≤ p.2 ∧ 1 < p.2) := by
    rw [Set.not_subset] at hnot_sub2
    obtain ⟨⟨x, y⟩, ⟨hpC, hx, hy⟩, hnotin⟩ := hnot_sub2
    simp only [Set.mem_prod, Set.mem_Icc, not_and, not_le] at hnotin
    by_cases hx1 : -1 ≤ x
    · right; exact ⟨(x, y), hpC, hx, hy, hnotin ⟨hx1, hx⟩ hy⟩
    · left; exact ⟨(x, y), hpC, hx, hy, lt_of_not_ge hx1⟩
  have hex3 : (∃ p ∈ C, p.1 ≤ 0 ∧ p.2 ≤ 0 ∧ p.1 < -1) ∨ (∃ p ∈ C, p.1 ≤ 0 ∧ p.2 ≤ 0 ∧ p.2 < -1) := by
    rw [Set.not_subset] at hnot_sub3
    obtain ⟨⟨x, y⟩, ⟨hpC, hx, hy⟩, hnotin⟩ := hnot_sub3
    simp only [Set.mem_prod, Set.mem_Icc, not_and, not_le] at hnotin
    by_cases hx1 : -1 ≤ x
    · right; refine ⟨(x, y), hpC, hx, hy, ?_⟩
      by_contra hy_le; push Not at hy_le
      linarith [hnotin ⟨hx1, hx⟩ hy_le]
    · left; exact ⟨(x, y), hpC, hx, hy, lt_of_not_ge hx1⟩
  have hex4 : (∃ p ∈ C, 0 ≤ p.1 ∧ p.2 ≤ 0 ∧ 1 < p.1) ∨ (∃ p ∈ C, 0 ≤ p.1 ∧ p.2 ≤ 0 ∧ p.2 < -1) := by
    rw [Set.not_subset] at hnot_sub4
    obtain ⟨⟨x, y⟩, ⟨hpC, hx, hy⟩, hnotin⟩ := hnot_sub4
    simp only [Set.mem_prod, Set.mem_Icc, not_and, not_le] at hnotin
    by_cases hx1 : x ≤ 1
    · right; refine ⟨(x, y), hpC, hx, hy, ?_⟩
      by_contra hy_le; push Not at hy_le
      linarith [hnotin ⟨hx, hx1⟩ hy_le]
    · left; exact ⟨(x, y), hpC, hx, hy, lt_of_not_ge hx1⟩
  have hnb12 : ∀ p ∈ C, ∀ q ∈ C, 0 ≤ p.1 → q.1 ≤ 0 → 1 < p.2 → 1 < q.2 → False :=
    fun p hp q hq hpx hqx hpy hqy =>
      not_both_y_ge_one C hC.2.1 hC.2.2 h01 hp hq hpx hqx hpy.le hqy.le
  have hnb14 : ∀ p ∈ C, ∀ q ∈ C, 0 ≤ p.2 → q.2 ≤ 0 → 1 < p.1 → 1 < q.1 → False := by
    intro p hp q hq hpy hqy hpx hqx
    let C' := Prod.swap ⁻¹' C
    have hC' : Convex ℝ C' ∧ (0, 0) ∈ C' ∧ (0, 1) ∉ C' := by
      refine ⟨?_, ?_, ?_⟩
      · intro u hu v hv a b ha hb hab
        have : Prod.swap (a • u + b • v) = a • Prod.swap u + b • Prod.swap v := by
          ext <;> simp
        change Prod.swap (a • u + b • v) ∈ C
        rw [this]
        exact hC.2.1 hu hv ha hb hab
      · change (0, 0) ∈ C; exact hC.2.2
      · change (1, 0) ∉ C; exact h10
    have hp' : (p.2, p.1) ∈ C' := by change (p.1, p.2) ∈ C; exact hp
    have hq' : (q.2, q.1) ∈ C' := by change (q.1, q.2) ∈ C; exact hq
    exact not_both_y_ge_one C' hC'.1 hC'.2.1 hC'.2.2 hp' hq' hpy hqy hpx.le hqx.le
  have hnb23 : ∀ p ∈ C, ∀ q ∈ C, 0 ≤ p.2 → q.2 ≤ 0 → p.1 < -1 → q.1 < -1 → False := by
    intro p hp q hq hpy hqy hpx hqx
    let C' := rot90_eqv ⁻¹' C
    have hC' : Convex ℝ C' ∧ (0, 0) ∈ C' ∧ (0, 1) ∉ C' := by
      refine ⟨?_, ?_, ?_⟩
      · intro u hu v hv a b ha hb hab
        have : rot90_eqv (a • u + b • v) = a • rot90_eqv u + b • rot90_eqv v := by
          ext <;> simp [rot90_eqv_apply] <;> ring
        change rot90_eqv (a • u + b • v) ∈ C
        rw [this]
        exact hC.2.1 hu hv ha hb hab
      · change rot90_eqv (0, 0) ∈ C
        rw [rot90_eqv_apply]; simpa using hC.2.2
      · change rot90_eqv (0, 1) ∉ C
        rw [rot90_eqv_apply]; simpa using hm10
    have hp' : (p.2, -p.1) ∈ C' := by
      change rot90_eqv (p.2, -p.1) ∈ C
      rw [rot90_eqv_apply]; simpa using hp
    have hq' : (q.2, -q.1) ∈ C' := by
      change rot90_eqv (q.2, -q.1) ∈ C
      rw [rot90_eqv_apply]; simpa using hq
    exact not_both_y_ge_one C' hC'.1 hC'.2.1 hC'.2.2 hp' hq' hpy hqy (by linarith) (by linarith)
  have hnb34 : ∀ p ∈ C, ∀ q ∈ C, p.1 ≤ 0 → 0 ≤ q.1 → p.2 < -1 → q.2 < -1 → False := by
    intro p hp q hq hpx hqx hpy hqy
    let rot180 : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) := rot90_eqv.trans rot90_eqv
    have h180 : ∀ u : ℝ × ℝ, rot180 u = (-u.1, -u.2) := fun u => by
      dsimp [rot180]
      change rot90_eqv (rot90_eqv u) = (-u.1, -u.2)
      rw [rot90_eqv_apply, rot90_eqv_apply]
    let C' := rot180 ⁻¹' C
    have hC' : Convex ℝ C' ∧ (0, 0) ∈ C' ∧ (0, 1) ∉ C' := by
      refine ⟨?_, ?_, ?_⟩
      · intro u hu v hv a b ha hb hab
        have : rot180 (a • u + b • v) = a • rot180 u + b • rot180 v := by
          ext <;> simp [h180] <;> ring
        change rot180 (a • u + b • v) ∈ C
        rw [this]
        exact hC.2.1 hu hv ha hb hab
      · change rot180 (0, 0) ∈ C; rw [h180]; simpa using hC.2.2
      · change rot180 (0, 1) ∉ C; rw [h180]; simpa using h0m1
    have hp' : (-p.1, -p.2) ∈ C' := by
      change rot180 (-p.1, -p.2) ∈ C; rw [h180]; simpa using hp
    have hq' : (-q.1, -q.2) ∈ C' := by
      change rot180 (-q.1, -q.2) ∈ C; rw [h180]; simpa using hq
    exact not_both_y_ge_one C' hC'.1 hC'.2.1 hC'.2.2 hp' hq' (by linarith) (by linarith) (by linarith) (by linarith)
  rcases hex1 with hp1 | hp1'
  · have hp2 : ∃ p ∈ C, p.1 ≤ 0 ∧ 0 ≤ p.2 ∧ 1 < p.2 := by
      rcases hex2 with ⟨q, hqC, hqx, hqy, hqlt⟩ | hp2
      · rcases hex3 with ⟨r, hrC, hrx, hry, hrlt⟩ | ⟨r, hrC, hrx, hry, hrlt⟩
        · exact False.elim (hnb23 q hqC r hrC hqy hry hqlt hrlt)
        · rcases hex4 with ⟨s, hsC, hsx, hsy, hslt⟩ | ⟨s, hsC, hsx, hsy, hslt⟩
          · obtain ⟨p, hpC, hpx, hpy, hplt⟩ := hp1
            exact False.elim (hnb14 p hpC s hsC hpy hsy hplt hslt)
          · exact False.elim (hnb34 r hrC s hsC hrx hsx hrlt hslt)
      · exact hp2
    have hp3 : ∃ p ∈ C, p.1 ≤ 0 ∧ p.2 ≤ 0 ∧ p.1 < -1 := by
      rcases hex3 with hp3 | ⟨r, hrC, hrx, hry, hrlt⟩
      · exact hp3
      · rcases hex4 with ⟨s, hsC, hsx, hsy, hslt⟩ | ⟨s, hsC, hsx, hsy, hslt⟩
        · obtain ⟨p, hpC, hpx, hpy, hplt⟩ := hp1
          exact False.elim (hnb14 p hpC s hsC hpy hsy hplt hslt)
        · exact False.elim (hnb34 r hrC s hsC hrx hsx hrlt hslt)
    have hp4 : ∃ p ∈ C, 0 ≤ p.1 ∧ p.2 ≤ 0 ∧ p.2 < -1 := by
      rcases hex4 with ⟨s, hsC, hsx, hsy, hslt⟩ | hp4
      · obtain ⟨p, hpC, hpx, hpy, hplt⟩ := hp1
        exact False.elim (hnb14 p hpC s hsC hpy hsy hplt hslt)
      · exact hp4
    have hle1 := cyclic_volume_le_one C hC h01 hm10 h0m1 h10 hCeven hp1 hp2 hp3 hp4
    exact (not_lt_of_ge hle1) hQ1_gt1
  · have hp2' : ∃ p ∈ C, p.1 ≤ 0 ∧ 0 ≤ p.2 ∧ p.1 < -1 := by
      rcases hex2 with hp2 | ⟨q, hqC, hqx, hqy, hqlt⟩
      · exact hp2
      · obtain ⟨p, hpC, hpx, hpy, hplt⟩ := hp1'
        exact False.elim (hnb12 p hpC q hqC hpx hqx hplt hqlt)
    have hp3' : ∃ p ∈ C, p.1 ≤ 0 ∧ p.2 ≤ 0 ∧ p.2 < -1 := by
      rcases hex3 with ⟨r, hrC, hrx, hry, hrlt⟩ | hp3
      · obtain ⟨q, hqC, hqx, hqy, hqlt⟩ := hp2'
        exact False.elim (hnb23 q hqC r hrC hqy hry hqlt hrlt)
      · exact hp3
    have hp4' : ∃ p ∈ C, 0 ≤ p.1 ∧ p.2 ≤ 0 ∧ 1 < p.1 := by
      rcases hex4 with hp4 | ⟨s, hsC, hsx, hsy, hslt⟩
      · exact hp4
      · obtain ⟨r, hrC, hrx, hry, hrlt⟩ := hp3'
        exact False.elim (hnb34 r hrC s hsC hrx hsx hrlt hslt)
    let C' := neg_x_eqv ⁻¹' C
    have hC'_closed : IsClosed C' := by
      have hpre : C' = (fun p : ℝ × ℝ => (-p.1, p.2)) ⁻¹' C := rfl
      rw [hpre]
      exact hC.1.preimage (continuous_fst.neg.prodMk continuous_snd)
    have hC'_conv : Convex ℝ C' := by
      intro u hu v hv a b ha hb hab
      have : neg_x_eqv (a • u + b • v) = a • neg_x_eqv u + b • neg_x_eqv v := by
        ext <;> simp [neg_x_eqv_apply] <;> ring
      change neg_x_eqv (a • u + b • v) ∈ C
      rw [this]
      exact hC.2.1 hu hv ha hb hab
    have hC'_0 : (0, 0) ∈ C' := by
      change neg_x_eqv (0, 0) ∈ C; rw [neg_x_eqv_apply]; simpa using hC.2.2
    have h01' : (0, 1) ∉ C' := by
      change neg_x_eqv (0, 1) ∉ C; rw [neg_x_eqv_apply]; simpa using h01
    have hm10' : (-1, 0) ∉ C' := by
      change neg_x_eqv (-1, 0) ∉ C; rw [neg_x_eqv_apply]; simpa using h10
    have h0m1' : (0, -1) ∉ C' := by
      change neg_x_eqv (0, -1) ∉ C; rw [neg_x_eqv_apply]; simpa using h0m1
    have h10' : (1, 0) ∉ C' := by
      change neg_x_eqv (1, 0) ∉ C; rw [neg_x_eqv_apply]; simpa using hm10
    have hq1 : C' ∩ {p : ℝ × ℝ | p.1 ≥ 0 ∧ p.2 ≥ 0} = neg_x_eqv ⁻¹' Q₂ := by
      ext ⟨x, y⟩; simp [C', Q₂, neg_x_eqv_apply]
    have hq4 : C' ∩ {p : ℝ × ℝ | p.1 ≥ 0 ∧ p.2 ≤ 0} = neg_x_eqv ⁻¹' Q₃ := by
      ext ⟨x, y⟩; simp [C', Q₃, neg_x_eqv_apply]
    have hq2 : C' ∩ {p : ℝ × ℝ | p.1 ≤ 0 ∧ p.2 ≥ 0} = neg_x_eqv ⁻¹' Q₁ := by
      ext ⟨x, y⟩; simp [C', Q₁, neg_x_eqv_apply]
    have hq3 : C' ∩ {p : ℝ × ℝ | p.1 ≤ 0 ∧ p.2 ≤ 0} = neg_x_eqv ⁻¹' Q₄ := by
      ext ⟨x, y⟩; simp [C', Q₄, neg_x_eqv_apply]
    have heven' : volume (C' ∩ {p : ℝ × ℝ | p.1 ≥ 0 ∧ p.2 ≥ 0}) =
           volume (C' ∩ {p : ℝ × ℝ | p.1 ≥ 0 ∧ p.2 ≤ 0}) ∧
           volume (C' ∩ {p : ℝ × ℝ | p.1 ≥ 0 ∧ p.2 ≤ 0}) =
           volume (C' ∩ {p : ℝ × ℝ | p.1 ≤ 0 ∧ p.2 ≥ 0}) ∧
           volume (C' ∩ {p : ℝ × ℝ | p.1 ≤ 0 ∧ p.2 ≥ 0}) =
           volume (C' ∩ {p : ℝ × ℝ | p.1 ≤ 0 ∧ p.2 ≤ 0}) := by
      rw [hq1, hq4, hq2, hq3]
      repeat rw [volume_preimage_eq neg_x_eqv_mp]
      exact ⟨hQ_eq.2.2, hQ_eq.2.2.symm.trans (hQ_eq.2.1.symm.trans hQ_eq.1.symm), hQ_eq.1⟩
    have hle1 := cyclic_volume_le_one C' ⟨hC'_closed, hC'_conv, hC'_0⟩ h01' hm10' h0m1' h10' heven'
      (by obtain ⟨p, hp, hx, hy, hlt⟩ := hp2'; refine ⟨(-p.1, p.2), ?_, by linarith, hy, by linarith⟩
          change neg_x_eqv (-p.1, p.2) ∈ C; rw [neg_x_eqv_apply]; simpa using hp)
      (by obtain ⟨p, hp, hx, hy, hlt⟩ := hp1'; refine ⟨(-p.1, p.2), ?_, by linarith, hy, hlt⟩
          change neg_x_eqv (-p.1, p.2) ∈ C; rw [neg_x_eqv_apply]; simpa using hp)
      (by obtain ⟨p, hp, hx, hy, hlt⟩ := hp4'; refine ⟨(-p.1, p.2), ?_, by linarith, hy, by linarith⟩
          change neg_x_eqv (-p.1, p.2) ∈ C; rw [neg_x_eqv_apply]; simpa using hp)
      (by obtain ⟨p, hp, hx, hy, hlt⟩ := hp3'; refine ⟨(-p.1, p.2), ?_, by linarith, hy, hlt⟩
          change neg_x_eqv (-p.1, p.2) ∈ C; rw [neg_x_eqv_apply]; simpa using hp)
    rw [hq1, volume_preimage_eq neg_x_eqv_mp] at hle1
    exact (not_lt_of_ge hle1) hQ2_gt1

end Thsis.Unit126
