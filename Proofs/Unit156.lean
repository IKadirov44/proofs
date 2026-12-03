import Statements.PutnamBench.Putnam1989B6

open Nat Filter Topology Set ProbabilityTheory
open PutnamBench

namespace Thsis.Unit156

/-- Unit 156: PutnamBench.putnam_1989_b6 (Putnam 1989 B6). Prove exactly this statement; do not change it. -/
theorem proof (n : ℕ) [NeZero n]
    (I : (Fin n → ℝ) → Fin (n + 2) → ℝ)
    (I_def : ∀ x, I x = Fin.cons 0 (Fin.snoc x 1))
    (X : Set (Fin n → ℝ))
    (X_def : ∀ x, x ∈ X ↔ 0 < x 0 ∧ x (-1) < 1 ∧ StrictMono x)
    (S : (ℝ → ℝ) → (Fin (n + 2) → ℝ) → ℝ)
    (S_def : ∀ f x, S f x = ∑ i : Fin n.succ, (x i.succ - x i.castSucc) * f (x i.succ)) :
    ∃ P : Polynomial ℝ,
      P.degree = n ∧
      (∀ t ∈ Icc 0 1, P.eval t ∈ Icc 0 1) ∧
      (∀ f : ℝ → ℝ, f 1 = 0 → ContinuousOn f (Icc 0 1) →
        ∫ x, S f (I x) ∂ℙ[|X] = ∫ t in (0)..1, f t * P.eval t) := by
  have hn_pos : 0 < n := NeZero.pos n
  let simplex : ∀ (m : ℕ), ℝ → ℝ → Set (Fin m → ℝ) := fun m a b =>
    {x | (∀ i, a < x i ∧ x i < b) ∧ StrictMono x}
  have hsimplex_meas : ∀ (m : ℕ) (a b : ℝ), MeasurableSet (simplex m a b) := by
    intro m a b
    have h1 : MeasurableSet {x : Fin m → ℝ | ∀ i, a < x i ∧ x i < b} := by
      rw [show {x : Fin m → ℝ | ∀ i, a < x i ∧ x i < b} = ⋂ i : Fin m, {x | a < x i ∧ x i < b} by ext; simp]
      refine MeasurableSet.iInter fun i => ?_
      exact (measurableSet_lt measurable_const (measurable_pi_apply i)).inter
        (measurableSet_lt (measurable_pi_apply i) measurable_const)
    have h2 : MeasurableSet {x : Fin m → ℝ | StrictMono x} := by
      have heq : {x : Fin m → ℝ | StrictMono x} =
          ⋂ (i : Fin m) (j : Fin m) (_ : i < j), {x : Fin m → ℝ | x i < x j} := by
        ext x
        simp [StrictMono]
      rw [heq]
      refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => ?_
      exact measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)
    exact h1.inter h2
  have hvol_simplex : ∀ (m : ℕ) (a b : ℝ), a ≤ b →
      MeasureTheory.volume (simplex m a b) = ENNReal.ofReal ((b - a) ^ m / (m ! : ℝ)) := by
    intro m
    induction m with
    | zero =>
      intro a b _
      have huniv : simplex 0 a b = Set.univ := by
        ext x
        simp [simplex, StrictMono]
      rw [huniv, show (MeasureTheory.volume : MeasureTheory.Measure (Fin 0 → ℝ)) =
          MeasureTheory.Measure.pi (fun _ => MeasureTheory.volume) from rfl,
        MeasureTheory.Measure.pi_univ]
      simp
    | succ m ih =>
      intro a b hab
      let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm
      have he_pres : MeasureTheory.MeasurePreserving e
          (MeasureTheory.volume.prod MeasureTheory.volume) MeasureTheory.volume :=
        (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm
      have hpre : e ⁻¹' (simplex (m + 1) a b) =
          {p : ℝ × (Fin m → ℝ) | a < p.1 ∧ p.1 < b ∧ p.2 ∈ simplex m p.1 b} := by
        ext ⟨t, y⟩
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, simplex, e,
          MeasurableEquiv.piFinSuccAbove_symm_apply]
        constructor
        · rintro ⟨hmem, hmono⟩
          refine ⟨(hmem 0).1, (hmem 0).2, fun j => ⟨?_, (hmem j.succ).2⟩, fun i j hij => ?_⟩
          · exact hmono (show (0 : Fin (m + 1)) < j.succ from Fin.lt_def.mpr (Nat.zero_lt_succ j.val))
          · exact hmono (show i.succ < j.succ from Fin.lt_def.mpr (Nat.succ_lt_succ (Fin.lt_def.mp hij)))
        · rintro ⟨ht1, ht2, hy1, hymono⟩
          refine ⟨Fin.cases ⟨ht1, ht2⟩ (fun j => ⟨lt_trans ht1 (hy1 j).1, (hy1 j).2⟩), ?_⟩
          intro i j
          refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j <;> intro hij
          · exact absurd hij (lt_irrefl 0)
          · exact (hy1 j').1
          · exact absurd hij (not_lt_of_gt (Fin.succ_pos i'))
          · exact hymono (Fin.succ_lt_succ_iff.mp hij)
      have hvol_eq : MeasureTheory.volume (simplex (m + 1) a b) =
          (MeasureTheory.volume.prod MeasureTheory.volume)
            {p : ℝ × (Fin m → ℝ) | a < p.1 ∧ p.1 < b ∧ p.2 ∈ simplex m p.1 b} := by
        rw [← hpre, he_pres.measure_preimage (hsimplex_meas (m + 1) a b).nullMeasurableSet]
      rw [hvol_eq, MeasureTheory.Measure.prod_apply]
      · have hl : ∫⁻ t : ℝ, MeasureTheory.volume
            (Prod.mk t ⁻¹' {p : ℝ × (Fin m → ℝ) | a < p.1 ∧ p.1 < b ∧ p.2 ∈ simplex m p.1 b}) =
            ∫⁻ t in Set.Ioo a b, ENNReal.ofReal ((b - t) ^ m / (m ! : ℝ)) := by
          rw [← MeasureTheory.lintegral_indicator measurableSet_Ioo]
          refine MeasureTheory.lintegral_congr fun t => ?_
          by_cases ht : t ∈ Set.Ioo a b
          · have hsub : Prod.mk t ⁻¹' {p : ℝ × (Fin m → ℝ) | a < p.1 ∧ p.1 < b ∧ p.2 ∈ simplex m p.1 b} =
                simplex m t b := by
              ext y
              simp [ht.1, ht.2]
            rw [Set.indicator_of_mem ht, hsub, ih t b ht.2.le]
          · have hsub : Prod.mk t ⁻¹' {p : ℝ × (Fin m → ℝ) | a < p.1 ∧ p.1 < b ∧ p.2 ∈ simplex m p.1 b} =
                ∅ := by
              ext y
              simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
              rintro ⟨h1, h2, _⟩
              exact ht ⟨h1, h2⟩
            rw [Set.indicator_of_notMem ht, hsub, MeasureTheory.measure_empty]
        rw [hl]
        have hint : IntervalIntegrable (fun t => (b - t) ^ m / (m ! : ℝ)) MeasureTheory.volume a b :=
          (Continuous.intervalIntegrable (by continuity) a b)
        have hpos : ∀ t ∈ Set.Ioo a b, 0 ≤ (b - t) ^ m / (m ! : ℝ) := by
          intro t ht
          have : 0 ≤ b - t := sub_nonneg.mpr ht.2.le
          positivity
        rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal (hint.1.mono_set Set.Ioo_subset_Ioc_self)
          (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioo hpos)]
        congr 1
        rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab]
        rw [intervalIntegral.integral_div,
          intervalIntegral.integral_comp_sub_left (fun t => t ^ m) b]
        simp only [sub_self, integral_pow, zero_pow (Nat.succ_ne_zero m),
          sub_zero]
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
        field_simp
      · rw [← hpre]
        exact (hsimplex_meas (m + 1) a b).preimage e.measurable
  let J_integrand : ∀ (m : ℕ), ℝ → (ℝ → ℝ) → (Fin m → ℝ) → ℝ := fun m a f x =>
    ∑ i : Fin m, (x i - if h : i.val = 0 then a else x ⟨i.val - 1, by omega⟩) * f (x i)
  have hJ_int : ∀ (m : ℕ) (a b : ℝ) (f : ℝ → ℝ), a ≤ b → ContinuousOn f (Icc a b) →
      ∫ x in simplex m a b, J_integrand m a f x =
        (1 / (m ! : ℝ)) * ∫ t in a..b, f t * ((b - a) ^ m - (b - t) ^ m) := by
    intro m
    induction m with
    | zero =>
      intro a b f _ _
      simp [J_integrand]
    | succ m ih =>
      intro a b f hab hf
      rcases eq_or_lt_of_le hab with rfl | hab_lt
      · have hemp : simplex (m + 1) a a = ∅ := by
          ext x
          simp only [simplex, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
          intro h _
          linarith [(h 0).1, (h 0).2]
        rw [hemp, MeasureTheory.setIntegral_empty, intervalIntegral.integral_same, mul_zero]
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
      have hM_nonneg : 0 ≤ M := le_trans (norm_nonneg _) (hM a ⟨le_rfl, hab⟩)
      let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm
      have he_pres : MeasureTheory.MeasurePreserving e
          (MeasureTheory.volume.prod MeasureTheory.volume) MeasureTheory.volume :=
        (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm
      let U : Set (ℝ × (Fin m → ℝ)) :=
        {p | a < p.1 ∧ p.1 < b ∧ p.2 ∈ simplex m p.1 b}
      have hpre : e ⁻¹' (simplex (m + 1) a b) = U := by
        ext ⟨t, y⟩
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, simplex, e, U,
          MeasurableEquiv.piFinSuccAbove_symm_apply]
        constructor
        · rintro ⟨hmem, hmono⟩
          refine ⟨(hmem 0).1, (hmem 0).2, fun j => ⟨?_, (hmem j.succ).2⟩, fun i j hij => ?_⟩
          · exact hmono (show (0 : Fin (m + 1)) < j.succ from Fin.lt_def.mpr (Nat.zero_lt_succ j.val))
          · exact hmono (show i.succ < j.succ from Fin.lt_def.mpr (Nat.succ_lt_succ (Fin.lt_def.mp hij)))
        · rintro ⟨ht1, ht2, hy1, hymono⟩
          refine ⟨Fin.cases ⟨ht1, ht2⟩ (fun j => ⟨lt_trans ht1 (hy1 j).1, (hy1 j).2⟩), ?_⟩
          intro i j
          refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j <;> intro hij
          · exact absurd hij (lt_irrefl 0)
          · exact (hy1 j').1
          · exact absurd hij (not_lt_of_gt (Fin.succ_pos i'))
          · exact hymono (Fin.succ_lt_succ_iff.mp hij)
      have hU_meas : MeasurableSet U := by
        rw [← hpre]
        exact (hsimplex_meas (m + 1) a b).preimage e.measurable
      have hU_vol : (MeasureTheory.volume.prod MeasureTheory.volume) U < ⊤ := by
        rw [← hpre, he_pres.measure_preimage (hsimplex_meas (m + 1) a b).nullMeasurableSet,
          hvol_simplex (m + 1) a b hab]
        exact ENNReal.ofReal_lt_top
      have hJ_split : ∀ (t : ℝ) (y : Fin m → ℝ),
          J_integrand (m + 1) a f (e (t, y)) = (t - a) * f t + J_integrand m t f y := by
        intro t y
        simp only [J_integrand, e, MeasurableEquiv.piFinSuccAbove_symm_apply,
          Fin.sum_univ_succ, Fin.val_zero, ↓reduceDIte,
          Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : j.val = 0
        · simp [hj]
        · simp only [hj, ↓reduceDIte]
          congr 2
          have hj1 : 0 < j.val := Nat.pos_of_ne_zero hj
          have hj_sub : j.val - 1 < m := Nat.lt_of_lt_of_le (Nat.sub_lt hj1 one_pos) j.isLt.le
          have hidx : (⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : Fin (m + 1)) =
              (⟨j.val - 1, hj_sub⟩ : Fin m).succ := by
            ext; simp only [Fin.val_succ]; omega
          erw [hidx]
          dsimp only [Fin.insertNthEquiv, Equiv.coe_fn_mk]
          rw [Fin.insertNth_zero]
          exact Fin.cons_succ _ _ _
      let g : ℝ × (Fin m → ℝ) → ℝ := fun p => (p.1 - a) * f p.1 + J_integrand m p.1 f p.2
      have hg_cont : ContinuousOn g U := by
        have hf1 : ContinuousOn (fun p : ℝ × (Fin m → ℝ) => f p.1) U :=
          hf.comp continuous_fst.continuousOn (fun ⟨t, y⟩ hp => ⟨hp.1.le, hp.2.1.le⟩)
        have h1 : ContinuousOn (fun p : ℝ × (Fin m → ℝ) => (p.1 - a) * f p.1) U :=
          (continuous_fst.continuousOn.sub continuousOn_const).mul hf1
        have h2 : ContinuousOn (fun p : ℝ × (Fin m → ℝ) => J_integrand m p.1 f p.2) U := by
          refine continuousOn_finsetSum _ fun i _ => ?_
          have hfi : ContinuousOn (fun p : ℝ × (Fin m → ℝ) => f (p.2 i)) U :=
            hf.comp ((continuous_apply i).comp continuous_snd).continuousOn
              (fun ⟨t, y⟩ hp => ⟨(hp.1.trans (hp.2.2.1 i).1).le, (hp.2.2.1 i).2.le⟩)
          have hsub : ContinuousOn (fun p : ℝ × (Fin m → ℝ) =>
              p.2 i - if h : i.val = 0 then p.1 else p.2 ⟨i.val - 1, by omega⟩) U := by
            refine ((continuous_apply i).comp continuous_snd).continuousOn.sub ?_
            by_cases hi : i.val = 0
            · simp only [hi, ↓reduceDIte]
              exact continuous_fst.continuousOn
            · simp only [hi, ↓reduceDIte]
              exact ((continuous_apply (⟨i.val - 1, by omega⟩ : Fin m)).comp continuous_snd).continuousOn
          exact hsub.mul hfi
        exact h1.add h2
      have hg_int : MeasureTheory.Integrable (U.indicator g)
          (MeasureTheory.volume.prod MeasureTheory.volume) := by
        rw [MeasureTheory.integrable_indicator_iff hU_meas]
        refine MeasureTheory.IntegrableOn.of_bound hU_vol (hg_cont.aestronglyMeasurable hU_meas)
          ((m + 1 : ℝ) * (b - a) * M) ?_
        filter_upwards [MeasureTheory.ae_restrict_mem hU_meas] with ⟨t, y⟩ hp
        have ht_mem : t ∈ Icc a b := ⟨hp.1.le, hp.2.1.le⟩
        have hterm1 : ‖(t - a) * f t‖ ≤ (b - a) * M := by
          rw [norm_mul, Real.norm_of_nonneg (sub_nonneg.mpr hp.1.le)]
          exact mul_le_mul (sub_le_sub_right hp.2.1.le a) (hM t ht_mem) (norm_nonneg _)
            (sub_nonneg.mpr hab)
        have hterm2 : ‖J_integrand m t f y‖ ≤ (m : ℝ) * (b - a) * M := by
          refine (norm_sum_le _ _).trans ?_
          have hle : ∀ i : Fin m, ‖(y i - if h : i.val = 0 then t else y ⟨i.val - 1, by omega⟩) * f (y i)‖ ≤
              (b - a) * M := by
            intro i
            have hyi_mem : y i ∈ Icc a b := ⟨(hp.1.trans (hp.2.2.1 i).1).le, (hp.2.2.1 i).2.le⟩
            have hdiff : ‖y i - if h : i.val = 0 then t else y ⟨i.val - 1, by omega⟩‖ ≤ b - a := by
              rw [Real.norm_eq_abs, abs_le]
              by_cases hi : i.val = 0
              · simp only [hi, ↓reduceDIte]
                have h1 := (hp.2.2.1 i).1
                have h2 := (hp.2.2.1 i).2
                constructor <;> linarith [hp.1]
              · simp only [hi, ↓reduceDIte]
                have h1 := hp.2.2.2 (show (⟨i.val - 1, by omega⟩ : Fin m) < i by simp [Fin.lt_def]; omega)
                have h2 := (hp.2.2.1 i).2
                have h3 := hp.1.trans (hp.2.2.1 ⟨i.val - 1, by omega⟩).1
                constructor <;> linarith
            rw [norm_mul]
            exact mul_le_mul hdiff (hM (y i) hyi_mem) (norm_nonneg _) (sub_nonneg.mpr hab)
          calc ∑ i ∈ Finset.univ, ‖(y i - if h : i.val = 0 then t else y ⟨i.val - 1, by omega⟩) * f (y i)‖
              ≤ ∑ _i ∈ Finset.univ, (b - a) * M := Finset.sum_le_sum fun i _ => hle i
            _ = (m : ℝ) * (b - a) * M := by simp [mul_assoc]
        calc ‖g (t, y)‖ ≤ ‖(t - a) * f t‖ + ‖J_integrand m t f y‖ := norm_add_le _ _
          _ ≤ (b - a) * M + (m : ℝ) * (b - a) * M := add_le_add hterm1 hterm2
          _ = (m + 1 : ℝ) * (b - a) * M := by ring
      have hLHS_eq : ∫ x in simplex (m + 1) a b, J_integrand (m + 1) a f x =
          ∫ t in Ioo a b, ((t - a) * f t * ((b - t) ^ m / (m ! : ℝ)) +
            (1 / (m ! : ℝ)) * ∫ s in t..b, f s * ((b - t) ^ m - (b - s) ^ m)) := by
        have h1 : ∫ x in simplex (m + 1) a b, J_integrand (m + 1) a f x =
            ∫ p in U, g p := by
          rw [← hpre, ← he_pres.setIntegral_preimage_emb e.measurableEmbedding _ _]
          refine MeasureTheory.setIntegral_congr_fun (by rw [hpre]; exact hU_meas) fun ⟨t, y⟩ _ => ?_
          exact hJ_split t y
        rw [h1, ← MeasureTheory.integral_indicator hU_meas, MeasureTheory.Measure.volume_eq_prod,
          MeasureTheory.integral_prod _ hg_int]
        rw [← MeasureTheory.integral_indicator measurableSet_Ioo]
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
        by_cases ht : t ∈ Set.Ioo a b
        · have hsub : (fun y => U.indicator g (t, y)) =
              (simplex m t b).indicator (fun y => (t - a) * f t + J_integrand m t f y) := by
            ext y
            by_cases hy : y ∈ simplex m t b
            · have hp : (t, y) ∈ U := ⟨ht.1, ht.2, hy⟩
              simp [Set.indicator_of_mem hy, Set.indicator_of_mem hp, g]
            · have hp : (t, y) ∉ U := fun h => hy h.2.2
              simp [Set.indicator_of_notMem hy, Set.indicator_of_notMem hp]
          rw [Set.indicator_of_mem ht]
          dsimp only
          rw [hsub, MeasureTheory.integral_indicator (hsimplex_meas m t b)]
          have hvol_tb : (MeasureTheory.volume (simplex m t b)).toReal = (b - t) ^ m / (m ! : ℝ) := by
            rw [hvol_simplex m t b ht.2.le, ENNReal.toReal_ofReal (by positivity [sub_nonneg.mpr ht.2.le])]
          have hint_c : MeasureTheory.IntegrableOn (fun _ : Fin m → ℝ => (t - a) * f t)
              (simplex m t b) := by
            refine MeasureTheory.IntegrableOn.of_bound ?_ MeasureTheory.aestronglyMeasurable_const
              |(t - a) * f t| (Filter.Eventually.of_forall fun _ => by simp [Real.norm_eq_abs])
            rw [hvol_simplex m t b ht.2.le]
            exact ENNReal.ofReal_lt_top
          have hint_J : MeasureTheory.IntegrableOn (J_integrand m t f) (simplex m t b) := by
            have hvol_lt : MeasureTheory.volume (simplex m t b) < ⊤ := by
              rw [hvol_simplex m t b ht.2.le]
              exact ENNReal.ofReal_lt_top
            have hcontJ : ContinuousOn (J_integrand m t f) (simplex m t b) := by
              refine continuousOn_finsetSum _ fun i _ => ?_
              have hfi : ContinuousOn (fun y : Fin m → ℝ => f (y i)) (simplex m t b) :=
                hf.comp (continuous_apply i).continuousOn
                  (fun y hy => ⟨(ht.1.trans (hy.1 i).1).le, (hy.1 i).2.le⟩)
              have hsub : ContinuousOn (fun y : Fin m → ℝ =>
                  y i - if h : i.val = 0 then t else y ⟨i.val - 1, by omega⟩) (simplex m t b) := by
                refine (continuous_apply i).continuousOn.sub ?_
                by_cases hi : i.val = 0
                · simp only [hi, ↓reduceDIte]
                  exact continuousOn_const
                · simp only [hi, ↓reduceDIte]
                  exact (continuous_apply (⟨i.val - 1, by omega⟩ : Fin m)).continuousOn
              exact hsub.mul hfi
            refine MeasureTheory.IntegrableOn.of_bound hvol_lt
              (hcontJ.aestronglyMeasurable (hsimplex_meas m t b)) ((m : ℝ) * (b - a) * M) ?_
            filter_upwards [MeasureTheory.ae_restrict_mem (hsimplex_meas m t b)] with y hy
            refine (norm_sum_le _ _).trans ?_
            have hle : ∀ i : Fin m, ‖(y i - if h : i.val = 0 then t else y ⟨i.val - 1, by omega⟩) * f (y i)‖ ≤
                (b - a) * M := by
              intro i
              have hyi_mem : y i ∈ Icc a b := ⟨(ht.1.trans (hy.1 i).1).le, (hy.1 i).2.le⟩
              have hdiff : ‖y i - if h : i.val = 0 then t else y ⟨i.val - 1, by omega⟩‖ ≤ b - a := by
                rw [Real.norm_eq_abs, abs_le]
                by_cases hi : i.val = 0
                · simp only [hi, ↓reduceDIte]
                  have h1 := (hy.1 i).1
                  have h2 := (hy.1 i).2
                  constructor <;> linarith [ht.1]
                · simp only [hi, ↓reduceDIte]
                  have h1 := hy.2 (show (⟨i.val - 1, by omega⟩ : Fin m) < i by simp [Fin.lt_def]; omega)
                  have h2 := (hy.1 i).2
                  have h3 := ht.1.trans (hy.1 ⟨i.val - 1, by omega⟩).1
                  constructor <;> linarith
              rw [norm_mul]
              exact mul_le_mul hdiff (hM (y i) hyi_mem) (norm_nonneg _) (sub_nonneg.mpr hab)
            calc ∑ i ∈ Finset.univ, ‖(y i - if h : i.val = 0 then t else y ⟨i.val - 1, by omega⟩) * f (y i)‖
                ≤ ∑ _i ∈ Finset.univ, (b - a) * M := Finset.sum_le_sum fun i _ => hle i
              _ = (m : ℝ) * (b - a) * M := by simp [mul_assoc]
          rw [MeasureTheory.integral_add hint_c hint_J, MeasureTheory.setIntegral_const, smul_eq_mul,
            MeasureTheory.Measure.real_def,
            mul_comm ((MeasureTheory.volume (simplex m t b)).toReal), hvol_tb,
            ih t b f ht.2.le (hf.mono (Icc_subset_Icc ht.1.le le_rfl))]
        · have hsub : (fun y => U.indicator g (t, y)) = 0 := by
            ext y
            have hp : (t, y) ∉ U := fun h => ht ⟨h.1, h.2.1⟩
            simp [Set.indicator_of_notMem hp]
          rw [Set.indicator_of_notMem ht]
          dsimp only
          rw [hsub]; simp
      rw [hLHS_eq]
      let T : Set (ℝ × ℝ) := {p | a < p.1 ∧ p.1 < p.2 ∧ p.2 < b}
      have hT_meas : MeasurableSet T :=
        (measurableSet_lt measurable_const measurable_fst).inter
          ((measurableSet_lt measurable_fst measurable_snd).inter
            (measurableSet_lt measurable_snd measurable_const))
      have hT_sub : T ⊆ Set.Ioo a b ×ˢ Set.Ioo a b := by
        rintro ⟨t, s⟩ ⟨h1, h2, h3⟩
        exact ⟨⟨h1, h2.trans h3⟩, ⟨h1.trans h2, h3⟩⟩
      have hT_vol : (MeasureTheory.volume.prod MeasureTheory.volume) T < ⊤ :=
        (MeasureTheory.measure_mono hT_sub).trans_lt (by
          rw [MeasureTheory.Measure.prod_prod, Real.volume_Ioo]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
      let hfn : ℝ × ℝ → ℝ := fun p => f p.2 * ((b - p.1) ^ m - (b - p.2) ^ m)
      have hh_cont : ContinuousOn hfn T := by
        have hf2 : ContinuousOn (fun p : ℝ × ℝ => f p.2) T :=
          hf.comp continuous_snd.continuousOn (fun ⟨t, s⟩ hp => ⟨(hp.1.trans hp.2.1).le, hp.2.2.le⟩)
        have hp1 : ContinuousOn (fun p : ℝ × ℝ => (b - p.1) ^ m) T :=
          (continuousOn_const.sub continuous_fst.continuousOn).pow m
        have hp2 : ContinuousOn (fun p : ℝ × ℝ => (b - p.2) ^ m) T :=
          (continuousOn_const.sub continuous_snd.continuousOn).pow m
        exact hf2.mul (hp1.sub hp2)
      have hh_int : MeasureTheory.Integrable (T.indicator hfn)
          (MeasureTheory.volume.prod MeasureTheory.volume) := by
        rw [MeasureTheory.integrable_indicator_iff hT_meas]
        refine MeasureTheory.IntegrableOn.of_bound hT_vol (hh_cont.aestronglyMeasurable hT_meas)
          (M * (2 * (b - a) ^ m)) ?_
        filter_upwards [MeasureTheory.ae_restrict_mem hT_meas] with ⟨t, s⟩ hp
        have hts : s ∈ Icc a b := ⟨(hp.1.trans hp.2.1).le, hp.2.2.le⟩
        have h1 : ‖(b - t) ^ m - (b - s) ^ m‖ ≤ 2 * (b - a) ^ m := by
          have hbt : 0 ≤ b - t := sub_nonneg.mpr (hp.2.1.trans hp.2.2).le
          have hbs : 0 ≤ b - s := sub_nonneg.mpr hp.2.2.le
          have hle1 : (b - t) ^ m ≤ (b - a) ^ m := pow_le_pow_left₀ hbt (by linarith [hp.1]) m
          have hle2 : (b - s) ^ m ≤ (b - a) ^ m := pow_le_pow_left₀ hbs (by linarith [hp.1, hp.2.1]) m
          calc ‖(b - t) ^ m - (b - s) ^ m‖ ≤ ‖(b - t) ^ m‖ + ‖(b - s) ^ m‖ := norm_sub_le _ _
            _ = (b - t) ^ m + (b - s) ^ m := by rw [Real.norm_of_nonneg (pow_nonneg hbt _), Real.norm_of_nonneg (pow_nonneg hbs _)]
            _ ≤ (b - a) ^ m + (b - a) ^ m := add_le_add hle1 hle2
            _ = 2 * (b - a) ^ m := by ring
        rw [norm_mul]
        exact mul_le_mul (hM s hts) h1 (norm_nonneg _) hM_nonneg
      have hswap : ∫ t in Ioo a b, ∫ s in t..b, f s * ((b - t) ^ m - (b - s) ^ m) =
          ∫ s in Ioo a b, f s * (((b - a) ^ (m + 1) - (b - s) ^ (m + 1)) / (m + 1 : ℝ) -
            (s - a) * (b - s) ^ m) := by
        have hL : ∫ t in Ioo a b, ∫ s in t..b, f s * ((b - t) ^ m - (b - s) ^ m) =
            ∫ t, ∫ s, T.indicator hfn (t, s) := by
          rw [← MeasureTheory.integral_indicator measurableSet_Ioo]
          refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
          by_cases ht : t ∈ Set.Ioo a b
          · rw [Set.indicator_of_mem ht, intervalIntegral.integral_of_le ht.2.le,
              MeasureTheory.integral_Ioc_eq_integral_Ioo,
              ← MeasureTheory.integral_indicator measurableSet_Ioo]
            refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
            by_cases hs : s ∈ Set.Ioo t b
            · have hp : (t, s) ∈ T := ⟨ht.1, hs.1, hs.2⟩
              simp [Set.indicator_of_mem hs, Set.indicator_of_mem hp, hfn]
            · have hp : (t, s) ∉ T := fun h => hs ⟨h.2.1, h.2.2⟩
              simp [Set.indicator_of_notMem hs, Set.indicator_of_notMem hp]
          · have hzero : (fun s => T.indicator hfn (t, s)) = 0 := by
              ext s
              have hp : (t, s) ∉ T := fun h => ht ⟨h.1, h.2.1.trans h.2.2⟩
              simp [Set.indicator_of_notMem hp]
            rw [Set.indicator_of_notMem ht]
            dsimp only
            rw [hzero]; simp
        have hR : ∫ s, ∫ t, T.indicator hfn (t, s) =
            ∫ s in Ioo a b, f s * (((b - a) ^ (m + 1) - (b - s) ^ (m + 1)) / (m + 1 : ℝ) -
              (s - a) * (b - s) ^ m) := by
          rw [← MeasureTheory.integral_indicator measurableSet_Ioo]
          refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
          by_cases hs : s ∈ Set.Ioo a b
          · rw [Set.indicator_of_mem hs]
            dsimp only
            have hsub : (fun t => T.indicator hfn (t, s)) =
                (Set.Ioo a s).indicator (fun t => f s * ((b - t) ^ m - (b - s) ^ m)) := by
              ext t
              by_cases ht : t ∈ Set.Ioo a s
              · have hp : (t, s) ∈ T := ⟨ht.1, ht.2, hs.2⟩
                simp [Set.indicator_of_mem ht, Set.indicator_of_mem hp, hfn]
              · have hp : (t, s) ∉ T := fun h => ht ⟨h.1, h.2.1⟩
                simp [Set.indicator_of_notMem ht, Set.indicator_of_notMem hp]
            rw [hsub, MeasureTheory.integral_indicator measurableSet_Ioo,
              ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
              ← intervalIntegral.integral_of_le hs.1.le,
              intervalIntegral.integral_const_mul]
            congr 1
            rw [intervalIntegral.integral_sub
              ((show Continuous (fun t => (b - t) ^ m) from (continuous_const.sub continuous_id).pow m).intervalIntegrable a s)
              intervalIntegrable_const]
            rw [intervalIntegral.integral_comp_sub_left (fun t => t ^ m) b,
              integral_pow, intervalIntegral.integral_const, smul_eq_mul]
          · have hzero : (fun t => T.indicator hfn (t, s)) = 0 := by
              ext t
              have hp : (t, s) ∉ T := fun h => hs ⟨h.1.trans h.2.1, h.2.2⟩
              simp [Set.indicator_of_notMem hp]
            rw [Set.indicator_of_notMem hs]
            dsimp only
            rw [hzero]
            change ∫ _ : ℝ, (0 : ℝ) = 0
            exact MeasureTheory.integral_zero _ _
        have hh_int' : MeasureTheory.Integrable (Function.uncurry fun t s => T.indicator hfn (t, s))
            (MeasureTheory.volume.prod MeasureTheory.volume) := hh_int
        rw [hL, ← hR, MeasureTheory.integral_integral_swap hh_int']
      have hint1 : MeasureTheory.IntegrableOn (fun t => (t - a) * f t * ((b - t) ^ m / (m ! : ℝ)))
          (Set.Ioo a b) := by
        have hcont1 : ContinuousOn (fun t => (t - a) * f t * ((b - t) ^ m / (m ! : ℝ))) (Icc a b) :=
          ((continuousOn_id.sub continuousOn_const).mul hf).mul
            (((continuousOn_const.sub continuousOn_id).pow m).div_const _)
        exact (hcont1.intervalIntegrable_of_Icc hab).1.mono_set Set.Ioo_subset_Ioc_self
      have hint2 : MeasureTheory.IntegrableOn
          (fun t => (1 / (m ! : ℝ)) * ∫ s in t..b, f s * ((b - t) ^ m - (b - s) ^ m))
          (Set.Ioo a b) := by
        have hint_swap : MeasureTheory.Integrable
            (fun t => ∫ s, T.indicator hfn (t, s)) := hh_int.integral_prod_left
        have h_eq : ∀ t ∈ Set.Ioo a b,
            (∫ s, T.indicator hfn (t, s)) = ∫ s in t..b, f s * ((b - t) ^ m - (b - s) ^ m) := by
          intro t ht
          rw [intervalIntegral.integral_of_le ht.2.le, MeasureTheory.integral_Ioc_eq_integral_Ioo,
            ← MeasureTheory.integral_indicator measurableSet_Ioo]
          refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
          by_cases hs : s ∈ Set.Ioo t b
          · have hp : (t, s) ∈ T := ⟨ht.1, hs.1, hs.2⟩
            simp [Set.indicator_of_mem hs, Set.indicator_of_mem hp, hfn]
          · have hp : (t, s) ∉ T := fun h => hs ⟨h.2.1, h.2.2⟩
            simp [Set.indicator_of_notMem hs, Set.indicator_of_notMem hp]
        exact (hint_swap.integrableOn.congr_fun h_eq measurableSet_Ioo).const_mul _
      rw [MeasureTheory.integral_add hint1 hint2, MeasureTheory.integral_const_mul, hswap,
        ← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_add hint1 _]
      · rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab,
          ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun s _ => ?_
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
        field_simp
        ring
      · have hcont3 : ContinuousOn
            (fun s => (1 / (m ! : ℝ)) * (f s * (((b - a) ^ (m + 1) - (b - s) ^ (m + 1)) / (m + 1 : ℝ) -
              (s - a) * (b - s) ^ m))) (Icc a b) :=
          continuousOn_const.mul (hf.mul (((continuousOn_const.sub
            ((continuousOn_const.sub continuousOn_id).pow (m + 1))).div_const _).sub
            ((continuousOn_id.sub continuousOn_const).mul ((continuousOn_const.sub continuousOn_id).pow m))))
        exact (hcont3.intervalIntegrable_of_Icc hab).1.mono_set Set.Ioo_subset_Ioc_self
  refine ⟨1 - (1 - Polynomial.X) ^ n, ?_, ?_, ?_⟩
  · have hdeg1 : ((1 - Polynomial.X : Polynomial ℝ) ^ n).natDegree = n := by
      rw [Polynomial.natDegree_pow,
        show (1 - Polynomial.X : Polynomial ℝ) = -(Polynomial.X - Polynomial.C 1) by
          rw [Polynomial.C_1]; ring,
        Polynomial.natDegree_neg, Polynomial.natDegree_X_sub_C, mul_one]
    have hlt : (1 : Polynomial ℝ).natDegree < ((1 - Polynomial.X : Polynomial ℝ) ^ n).natDegree := by
      rw [Polynomial.natDegree_one, hdeg1]
      exact hn_pos
    have hnat : (1 - (1 - Polynomial.X : Polynomial ℝ) ^ n).natDegree = n := by
      rw [sub_eq_add_neg, Polynomial.natDegree_add_eq_right_of_natDegree_lt (by simpa using hlt)]
      simpa using hdeg1
    have hne : (1 - (1 - Polynomial.X : Polynomial ℝ) ^ n) ≠ 0 := by
      intro h
      rw [h, Polynomial.natDegree_zero] at hnat
      omega
    rw [Polynomial.degree_eq_natDegree hne, hnat]
  · intro t ht
    simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X,
      Set.mem_Icc] at ht ⊢
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    have h1t_le : 1 - t ≤ 1 := sub_le_self 1 ht.1
    have hpow1 : 0 ≤ (1 - t) ^ n := pow_nonneg h1t n
    have hpow2 : (1 - t) ^ n ≤ 1 := pow_le_one₀ h1t h1t_le
    constructor <;> linarith
  · intro f hf1 hf_cont
    have hX_eq : X = simplex n 0 1 := by
      ext x
      rw [X_def]
      simp only [simplex, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hx0, hx1, hmono⟩
        refine ⟨fun i => ⟨?_, ?_⟩, hmono⟩
        · exact lt_of_lt_of_le hx0 (hmono.monotone (Fin.zero_le i))
        · have hlast_val : (-1 : Fin n).val = n - 1 := by
            by_cases hn1 : n = 1
            · subst hn1; simp
            · have h1lt : 1 < n := by omega
              simp [Fin.val_neg, hn1, Nat.mod_eq_of_lt h1lt]
          have hlast : i ≤ (-1 : Fin n) := Fin.le_def.mpr (by omega)
          exact lt_of_le_of_lt (hmono.monotone hlast) hx1
      · rintro ⟨hmem, hmono⟩
        exact ⟨(hmem 0).1, (hmem (-1)).2, hmono⟩
    have hS_eq : ∀ x : Fin n → ℝ, S f (I x) = J_integrand n 0 f x := by
      intro x
      rw [S_def, Fin.sum_univ_castSucc]
      have hlast : (I x (Fin.last n).succ - I x (Fin.last n).castSucc) * f (I x (Fin.last n).succ) = 0 := by
        rw [I_def, Fin.cons_succ, Fin.snoc_last, hf1, mul_zero]
      rw [hlast, add_zero]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h1 : I x j.castSucc.succ = x j := by
        rw [I_def, Fin.cons_succ, Fin.snoc_castSucc]
      have h2 : I x j.castSucc.castSucc =
          if h : j.val = 0 then 0 else x ⟨j.val - 1, by omega⟩ := by
        rw [I_def]
        by_cases hj : j.val = 0
        · have hj0 : j.castSucc.castSucc = 0 := by ext; simp [hj]
          simp [hj, hj0]
        · have hj' : j.castSucc.castSucc = (⟨j.val - 1, by omega⟩ : Fin n).castSucc.succ := by
            ext; simp; omega
          simp only [hj, ↓reduceDIte, hj', Fin.cons_succ, Fin.snoc_castSucc]
      rw [h1, h2]
    have hvolX : MeasureTheory.volume X = ENNReal.ofReal (1 / (n ! : ℝ)) := by
      rw [hX_eq, hvol_simplex n 0 1 zero_le_one]
      simp
    have hcond : (ℙ[|X] : MeasureTheory.Measure (Fin n → ℝ)) =
        ENNReal.ofReal (n ! : ℝ) • MeasureTheory.volume.restrict X := by
      simp only [ProbabilityTheory.cond, hvolX]
      congr 1
      rw [← ENNReal.ofReal_inv_of_pos (by positivity)]
      simp
    rw [hcond, MeasureTheory.integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
    calc (n ! : ℝ) * ∫ x in X, S f (I x)
        = (n ! : ℝ) * ∫ x in simplex n 0 1, J_integrand n 0 f x := by
          rw [hX_eq]
          congr 1
          exact MeasureTheory.setIntegral_congr_fun (hsimplex_meas n 0 1) fun x _ => hS_eq x
      _ = (n ! : ℝ) * ((1 / (n ! : ℝ)) * ∫ t in (0)..1, f t * ((1 - 0) ^ n - (1 - t) ^ n)) := by
          rw [hJ_int n 0 1 f zero_le_one hf_cont]
      _ = ∫ t in (0)..1, f t * (1 - (1 - t) ^ n) := by
          have hn_fac : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
          rw [← mul_assoc, mul_one_div_cancel hn_fac, one_mul]
          simp
      _ = ∫ t in (0)..1, f t * (1 - (1 - Polynomial.X : Polynomial ℝ) ^ n).eval t := by
          simp

end Thsis.Unit156

