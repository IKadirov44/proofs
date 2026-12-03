import Statements.PutnamBench.Putnam1967A4

open Nat Topology Filter
open PutnamBench

namespace Thsis.Unit47

/-- Unit 47: PutnamBench.putnam_1967_a4 (Putnam 1967 A4). Prove exactly this statement; do not change it. -/
theorem proof (lambda : ℝ)
(hlambda : lambda > 1 / 2)
: ¬∃ u : ℝ → ℝ, MeasureTheory.IntegrableOn u (Set.Icc 0 1) ∧ ∀ x ∈ Set.Icc 0 1, u x = 1 + lambda * (∫ y in Set.Ioo x 1, u y * u (y - x)) := by
  open MeasureTheory in
  rintro ⟨u, hu_int, hu_eq⟩
  have hu_Ioo : IntegrableOn u (Set.Ioo 0 1) := hu_int.mono_set Set.Ioo_subset_Icc_self
  set I : ℝ := ∫ x in Set.Ioo 0 1, u x
  -- Define the measure-preserving involution psi(x, y) = (y - x, y) on ℝ × ℝ
  let psi : ℝ × ℝ → ℝ × ℝ := fun p => (p.2 - p.1, p.2)
  have hpsi_inv : ∀ p : ℝ × ℝ, psi (psi p) = p := by
    rintro ⟨x, y⟩
    simp [psi]
  have hpsi_mp : MeasurePreserving psi volume volume := by
    have h1 : MeasurePreserving (fun p : ℝ × ℝ => (-p.1, p.2)) (volume.prod volume) (volume.prod volume) :=
      (Measure.measurePreserving_neg (volume : Measure ℝ)).prod (MeasurePreserving.id volume)
    have h2 : MeasurePreserving (fun p : ℝ × ℝ => (p.1 + p.2, p.2)) (volume.prod volume) (volume.prod volume) :=
      Measure.measurePreserving_swap.comp ((measurePreserving_prod_add_right volume volume).comp Measure.measurePreserving_swap)
    rw [Measure.volume_eq_prod]
    have hcomp := h2.comp h1
    have hfun : (fun p : ℝ × ℝ => (p.1 + p.2, p.2)) ∘ (fun p : ℝ × ℝ => (-p.1, p.2)) = psi := by
      ext ⟨x, y⟩ <;> simp [psi, sub_eq_add_neg, add_comm]
    rwa [hfun] at hcomp
  let T : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < 1}
  have hT_meas : MeasurableSet T := by
    have h1 : MeasurableSet {p : ℝ × ℝ | 0 < p.1} := measurableSet_lt measurable_const measurable_fst
    have h2 : MeasurableSet {p : ℝ × ℝ | p.1 < p.2} := measurableSet_lt measurable_fst measurable_snd
    have h3 : MeasurableSet {p : ℝ × ℝ | p.2 < 1} := measurableSet_lt measurable_snd measurable_const
    exact h1.inter (h2.inter h3)
  have hpsi_T : psi ⁻¹' T = T := by
    ext ⟨x, y⟩
    simp only [Set.mem_preimage, T, Set.mem_ofPred_eq, psi]
    constructor <;> intro ⟨h1, h2, h3⟩ <;> refine ⟨by linarith, by linarith, by linarith⟩
  -- u p.2 * u p.1 is integrable on Ioo 0 1 ×ˢ Ioo 0 1
  have hprod_int : IntegrableOn (fun p : ℝ × ℝ => u p.2 * u p.1) (Set.Ioo 0 1 ×ˢ Set.Ioo 0 1) := by
    have h := (hu_Ioo.integrable).mul_prod (hu_Ioo.integrable)
    have hcomm : (fun p : ℝ × ℝ => u p.2 * u p.1) = (fun p : ℝ × ℝ => u p.1 * u p.2) := by
      ext p; ring
    rw [hcomm, IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact h
  have hT_sub : T ⊆ Set.Ioo 0 1 ×ˢ Set.Ioo 0 1 := by
    rintro ⟨x, y⟩ ⟨h1, h2, h3⟩
    exact ⟨⟨h1, lt_trans h2 h3⟩, ⟨lt_trans h1 h2, h3⟩⟩
  have hT_int_sym : IntegrableOn (fun p : ℝ × ℝ => u p.2 * u p.1) T :=
    hprod_int.mono_set hT_sub
  -- Pushforward via psi gives integrability and equality of integrals on T
  have hpsi_int : IntegrableOn (fun p : ℝ × ℝ => u p.2 * u (p.2 - p.1)) T := by
    have hmp_res : MeasurePreserving psi (volume.restrict T) (volume.restrict T) := by
      have := hpsi_mp.restrict_preimage hT_meas
      rwa [hpsi_T] at this
    let e : ℝ × ℝ ≃ᵐ ℝ × ℝ :=
      { toFun := psi
        invFun := psi
        left_inv := hpsi_inv
        right_inv := hpsi_inv
        measurable_toFun := hpsi_mp.measurable
        measurable_invFun := hpsi_mp.measurable }
    exact (hmp_res.integrable_comp_emb e.measurableEmbedding (g := fun p : ℝ × ℝ => u p.2 * u p.1)).mpr hT_int_sym
  have hpsi_eq_int : ∫ p in T, u p.2 * u (p.2 - p.1) = ∫ p in T, u p.2 * u p.1 := by
    have hmp_res : MeasurePreserving psi (volume.restrict T) (volume.restrict T) := by
      have := hpsi_mp.restrict_preimage hT_meas
      rwa [hpsi_T] at this
    let e : ℝ × ℝ ≃ᵐ ℝ × ℝ :=
      { toFun := psi
        invFun := psi
        left_inv := hpsi_inv
        right_inv := hpsi_inv
        measurable_toFun := hpsi_mp.measurable
        measurable_invFun := hpsi_mp.measurable }
    exact hmp_res.integral_comp e.measurableEmbedding (fun p : ℝ × ℝ => u p.2 * u p.1)
  -- Compute ∫ p in T, u p.2 * u p.1 = (1 / 2) * I ^ 2
  have hT_val : ∫ p in T, u p.2 * u p.1 = (1 / 2) * I ^ 2 := by
    let T2 : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1 ∧ p.1 < 1}
    have hT2_meas : MeasurableSet T2 := by
      have h1 : MeasurableSet {p : ℝ × ℝ | 0 < p.2} := measurableSet_lt measurable_const measurable_snd
      have h2 : MeasurableSet {p : ℝ × ℝ | p.2 < p.1} := measurableSet_lt measurable_snd measurable_fst
      have h3 : MeasurableSet {p : ℝ × ℝ | p.1 < 1} := measurableSet_lt measurable_fst measurable_const
      exact h1.inter (h2.inter h3)
    have hT2_sub : T2 ⊆ Set.Ioo 0 1 ×ˢ Set.Ioo 0 1 := by
      rintro ⟨x, y⟩ ⟨h1, h2, h3⟩
      exact ⟨⟨lt_trans h1 h2, h3⟩, ⟨h1, lt_trans h2 h3⟩⟩
    have hT2_int : IntegrableOn (fun p : ℝ × ℝ => u p.2 * u p.1) T2 :=
      hprod_int.mono_set hT2_sub
    have hswap_T : Prod.swap ⁻¹' T = T2 := by
      ext ⟨x, y⟩
      simp [T, T2]
    have hT_eq_T2 : ∫ p in T2, u p.2 * u p.1 = ∫ p in T, u p.2 * u p.1 := by
      have hmp_swap : MeasurePreserving Prod.swap (volume.restrict T2) (volume.restrict T) := by
        have := (Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))).restrict_preimage hT_meas
        rwa [hswap_T] at this
      have heq := hmp_swap.integral_comp MeasurableEquiv.prodComm.measurableEmbedding
        (fun p : ℝ × ℝ => u p.2 * u p.1)
      have hcomm : (fun p : ℝ × ℝ => u (Prod.swap p).2 * u (Prod.swap p).1) = (fun p : ℝ × ℝ => u p.2 * u p.1) := by
        ext p; simp [mul_comm]
      rw [hcomm] at heq
      exact heq
    have hdisj : Disjoint T T2 := by
      rw [Set.disjoint_left]
      rintro ⟨x, y⟩ h1 h2
      linarith [h1.2.1, h2.2.1]
    have hdiag_null : volume {p : ℝ × ℝ | p.1 = p.2} = 0 := by
      have hmeas : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
        (isClosed_eq continuous_fst continuous_snd).measurableSet
      rw [Measure.volume_eq_prod, Measure.prod_apply hmeas]
      simp
    have hunion_ae : (T ∪ T2 : Set (ℝ × ℝ)) =ᵐ[volume] (Set.Ioo 0 1 ×ˢ Set.Ioo 0 1) := by
      change volume {p : ℝ × ℝ | ¬((p ∈ T ∪ T2) = (p ∈ Set.Ioo 0 1 ×ˢ Set.Ioo 0 1))} = 0
      apply measure_mono_null _ hdiag_null
      rintro ⟨x, y⟩ hne
      simp only [Set.mem_ofPred_eq] at hne ⊢
      by_contra hxy
      apply hne
      apply propext
      simp only [Set.mem_union, T, T2, Set.mem_prod, Set.mem_Ioo, Set.mem_ofPred_eq]
      rcases lt_or_gt_of_ne hxy with hlt | hgt
      · constructor
        · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
          · exact ⟨⟨h1, lt_trans h2 h3⟩, ⟨lt_trans h1 h2, h3⟩⟩
          · linarith
        · rintro ⟨⟨hx0, _⟩, ⟨_, hy1⟩⟩
          exact Or.inl ⟨hx0, hlt, hy1⟩
      · constructor
        · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
          · linarith
          · exact ⟨⟨lt_trans h1 h2, h3⟩, ⟨h1, lt_trans h2 h3⟩⟩
        · rintro ⟨⟨_, hx1⟩, ⟨hy0, _⟩⟩
          exact Or.inr ⟨hy0, hgt, hx1⟩
    have hsum_int : (∫ p in T, u p.2 * u p.1) + (∫ p in T2, u p.2 * u p.1) =
        ∫ p in Set.Ioo 0 1 ×ˢ Set.Ioo 0 1, u p.2 * u p.1 := by
      rw [← setIntegral_union hdisj hT2_meas hT_int_sym hT2_int, setIntegral_congr_set hunion_ae]
    have hprod_val : ∫ p in Set.Ioo 0 1 ×ˢ Set.Ioo 0 1, u p.2 * u p.1 = I ^ 2 := by
      have hcomm : (fun p : ℝ × ℝ => u p.2 * u p.1) = (fun p : ℝ × ℝ => u p.1 * u p.2) := by
        ext p; ring
      rw [hcomm, Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_mul]
      dsimp [I]
      ring
    linarith
  -- Now relate ∫ p in T, u p.2 * u (p.2 - p.1) to ∫ x in Ioo 0 1, ∫ y in Ioo x 1, u y * u (y - x) by Fubini
  have hfubini : ∫ p in T, u p.2 * u (p.2 - p.1) =
      ∫ x in Set.Ioo 0 1, ∫ y in Set.Ioo x 1, u y * u (y - x) := by
    have hind_int : Integrable (T.indicator (fun p : ℝ × ℝ => u p.2 * u (p.2 - p.1)))
        ((volume.restrict (Set.Ioo 0 1)).prod (volume.restrict (Set.Ioo 0 1))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      rw [← IntegrableOn, integrableOn_indicator_iff hT_meas]
      have hinter : T ∩ (Set.Ioo 0 1 ×ˢ Set.Ioo 0 1) = T := Set.inter_eq_left.mpr hT_sub
      rw [hinter]
      exact hpsi_int
    have hlhs : ∫ p in T, u p.2 * u (p.2 - p.1) =
        ∫ p, T.indicator (fun p : ℝ × ℝ => u p.2 * u (p.2 - p.1)) p
          ∂((volume.restrict (Set.Ioo 0 1)).prod (volume.restrict (Set.Ioo 0 1))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod, integral_indicator hT_meas]
      rw [Measure.restrict_restrict hT_meas, Set.inter_eq_left.mpr hT_sub]
    rw [hlhs, integral_prod _ hind_int]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro x hx
    dsimp only
    have hind_eq : ∀ y ∈ Set.Ioo 0 1,
        T.indicator (fun p : ℝ × ℝ => u p.2 * u (p.2 - p.1)) (x, y) =
        (Set.Ioo x 1).indicator (fun y => u y * u (y - x)) y := by
      intro y hy
      by_cases hxy : x < y
      · have h1 : (x, y) ∈ T := ⟨hx.1, hxy, hy.2⟩
        have h2 : y ∈ Set.Ioo x 1 := ⟨hxy, hy.2⟩
        rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
      · have h1 : (x, y) ∉ T := fun h => hxy h.2.1
        have h2 : y ∉ Set.Ioo x 1 := fun h => hxy h.1
        rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
    rw [setIntegral_congr_fun measurableSet_Ioo hind_eq, integral_indicator measurableSet_Ioo,
        Measure.restrict_restrict measurableSet_Ioo]
    have hinter : Set.Ioo x 1 ∩ Set.Ioo 0 1 = Set.Ioo x 1 := by
      ext y; simp only [Set.mem_inter_iff, Set.mem_Ioo]
      exact ⟨fun h => h.1, fun h => ⟨h, lt_trans hx.1 h.1, h.2⟩⟩
    rw [hinter]
  -- Integrate hu_eq over Ioo 0 1
  have hI_eq : I = 1 + lambda * ((1 / 2) * I ^ 2) := by
    have h1 : I = ∫ x in Set.Ioo 0 1, (1 + lambda * (∫ y in Set.Ioo x 1, u y * u (y - x))) :=
      setIntegral_congr_fun measurableSet_Ioo (fun x hx => hu_eq x (Set.Ioo_subset_Icc_self hx))
    have hint_rhs : IntegrableOn (fun x => ∫ y in Set.Ioo x 1, u y * u (y - x)) (Set.Ioo 0 1) := by
      have hind_int : Integrable (T.indicator (fun p : ℝ × ℝ => u p.2 * u (p.2 - p.1)))
          ((volume.restrict (Set.Ioo 0 1)).prod (volume.restrict (Set.Ioo 0 1))) := by
        rw [Measure.prod_restrict, ← Measure.volume_eq_prod, ← IntegrableOn,
            integrableOn_indicator_iff hT_meas, Set.inter_eq_left.mpr hT_sub]
        exact hpsi_int
      have hproj := hind_int.integral_prod_left
      refine hproj.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have hind_eq : ∀ y ∈ Set.Ioo 0 1,
          T.indicator (fun p : ℝ × ℝ => u p.2 * u (p.2 - p.1)) (x, y) =
          (Set.Ioo x 1).indicator (fun y => u y * u (y - x)) y := by
        intro y hy
        by_cases hxy : x < y
        · have h1' : (x, y) ∈ T := ⟨hx.1, hxy, hy.2⟩
          have h2' : y ∈ Set.Ioo x 1 := ⟨hxy, hy.2⟩
          rw [Set.indicator_of_mem h1', Set.indicator_of_mem h2']
        · have h1' : (x, y) ∉ T := fun h => hxy h.2.1
          have h2' : y ∉ Set.Ioo x 1 := fun h => hxy h.1
          rw [Set.indicator_of_notMem h1', Set.indicator_of_notMem h2']
      rw [setIntegral_congr_fun measurableSet_Ioo hind_eq, integral_indicator measurableSet_Ioo,
          Measure.restrict_restrict measurableSet_Ioo]
      have hinter : Set.Ioo x 1 ∩ Set.Ioo 0 1 = Set.Ioo x 1 := by
        ext y; simp only [Set.mem_inter_iff, Set.mem_Ioo]
        exact ⟨fun h => h.1, fun h => ⟨h, lt_trans hx.1 h.1, h.2⟩⟩
      rw [hinter]
    have hconst_int : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ioo 0 1) :=
      integrableOn_const (by simp)
    have h1_val : ∫ _x in Set.Ioo (0 : ℝ) 1, (1 : ℝ) = 1 := by simp
    calc I = ∫ x in Set.Ioo 0 1, (1 + lambda * (∫ y in Set.Ioo x 1, u y * u (y - x))) := h1
      _ = (∫ _x in Set.Ioo (0 : ℝ) 1, (1 : ℝ)) +
          ∫ x in Set.Ioo 0 1, lambda * (∫ y in Set.Ioo x 1, u y * u (y - x)) :=
            integral_add hconst_int (hint_rhs.const_mul lambda)
      _ = 1 + lambda * ((1 / 2) * I ^ 2) := by
            rw [h1_val, integral_const_mul, ← hfubini, hpsi_eq_int, hT_val]
  -- Contradiction: (lambda / 2) * I^2 - I + 1 = 0 has no real solution for lambda > 1/2
  by_cases hI0 : I = 0
  · rw [hI0] at hI_eq; linarith
  · have hI2_pos : 0 < I ^ 2 := sq_pos_of_ne_zero hI0
    nlinarith [sq_nonneg (I - 2)]

end Thsis.Unit47
