import Statements.PutnamBench.Putnam1993B4

open PutnamBench

namespace Thsis.Unit171

/-- Unit 171: PutnamBench.putnam_1993_b4 (Putnam 1993 B4). Prove exactly this statement; do not change it. -/
theorem proof (K : ℝ × ℝ → ℝ)
(f g : ℝ → ℝ)
(Kpos : ∀ x y : Set.Icc (0 : ℝ) 1, K (x, y) > 0)
(Kcont : ContinuousOn K {(x, y) : ℝ × ℝ | x ∈ Set.Icc 0 1 ∧ y ∈ Set.Icc 0 1})
(fgpos : ∀ x : Set.Icc (0 : ℝ) 1, f x > 0 ∧ g x > 0)
(fgcont : ContinuousOn f (Set.Icc 0 1) ∧ ContinuousOn g (Set.Icc 0 1))
(fgint : ∀ x : Set.Icc (0 : ℝ) 1, (∫ y in Set.Ioo 0 1, f y * K (x, y)) = g x ∧ (∫ y in Set.Ioo 0 1, g y * K (x, y)) = f x)
: ∀ x : Set.Icc (0 : ℝ) 1, f x = g x := by
  have hne : (Set.Icc (0 : ℝ) 1).Nonempty := ⟨0, by norm_num⟩
  have hratio_cont : ContinuousOn (fun x => f x / g x) (Set.Icc 0 1) :=
    fgcont.1.div fgcont.2 (fun x hx => ne_of_gt (fgpos ⟨x, hx⟩).2)
  obtain ⟨x₀, hx₀_mem, hx₀_max⟩ := isCompact_Icc.exists_isMaxOn hne hratio_cont
  set M : ℝ := f x₀ / g x₀
  have hfx₀ : f x₀ > 0 := (fgpos ⟨x₀, hx₀_mem⟩).1
  have hgx₀ : g x₀ > 0 := (fgpos ⟨x₀, hx₀_mem⟩).2
  have hMpos : M > 0 := div_pos hfx₀ hgx₀
  have hM_fx₀ : f x₀ = M * g x₀ := by
    dsimp [M]
    field_simp
  have hf_le : ∀ y ∈ Set.Icc (0 : ℝ) 1, f y ≤ M * g y := by
    intro y hy
    have hgy : g y > 0 := (fgpos ⟨y, hy⟩).2
    have hle : f y / g y ≤ M := hx₀_max hy
    exact (div_le_iff₀ hgy).mp hle
  have hKy_cont : ∀ x ∈ Set.Icc (0 : ℝ) 1, ContinuousOn (fun y => K (x, y)) (Set.Icc 0 1) := by
    intro x hx
    refine Kcont.comp (Continuous.continuousOn (continuous_const.prodMk continuous_id)) ?_
    intro y hy
    exact ⟨hx, hy⟩
  have h_int_fK : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      MeasureTheory.IntegrableOn (fun y => f y * K (x, y)) (Set.Ioo 0 1) := by
    intro x hx
    exact (fgcont.1.mul (hKy_cont x hx)).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have h_int_gK : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      MeasureTheory.IntegrableOn (fun y => g y * K (x, y)) (Set.Ioo 0 1) := by
    intro x hx
    exact (fgcont.2.mul (hKy_cont x hx)).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have hg_le : ∀ x ∈ Set.Icc (0 : ℝ) 1, g x ≤ M * f x := by
    intro x hx
    have h1 : (∫ y in Set.Ioo 0 1, f y * K (x, y)) = g x := (fgint ⟨x, hx⟩).1
    have h2 : (∫ y in Set.Ioo 0 1, g y * K (x, y)) = f x := (fgint ⟨x, hx⟩).2
    calc
      g x = ∫ y in Set.Ioo 0 1, f y * K (x, y) := h1.symm
      _ ≤ ∫ y in Set.Ioo 0 1, M * (g y * K (x, y)) := by
        refine MeasureTheory.setIntegral_mono_on (h_int_fK x hx) ((h_int_gK x hx).const_mul M)
          measurableSet_Ioo ?_
        intro y hy
        have hy' : y ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hy
        have hKpos : K (x, y) > 0 := Kpos ⟨x, hx⟩ ⟨y, hy'⟩
        have hmul : f y * K (x, y) ≤ (M * g y) * K (x, y) :=
          mul_le_mul_of_nonneg_right (hf_le y hy') hKpos.le
        linarith
      _ = M * ∫ y in Set.Ioo 0 1, g y * K (x, y) := MeasureTheory.integral_const_mul M _
      _ = M * f x := by rw [h2]
  have h_diff_nonneg : ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 ≤ (M * f y - g y) * K (x₀, y) := by
    intro y hy
    have hKpos : K (x₀, y) > 0 := Kpos ⟨x₀, hx₀_mem⟩ ⟨y, hy⟩
    exact mul_nonneg (sub_nonneg.mpr (hg_le y hy)) hKpos.le
  have h_diff_cont : ContinuousOn (fun y => (M * f y - g y) * K (x₀, y)) (Set.Icc 0 1) :=
    ((continuousOn_const.mul fgcont.1).sub fgcont.2).mul (hKy_cont x₀ hx₀_mem)
  have h_int_zero : (∫ y in Set.Ioo (0 : ℝ) 1, (M * f y - g y) * K (x₀, y)) = 0 := by
    have h_eq : (fun y => (M * f y - g y) * K (x₀, y)) =
        (fun y => M * (f y * K (x₀, y)) - g y * K (x₀, y)) := by
      ext y; ring
    rw [h_eq, MeasureTheory.integral_sub ((h_int_fK x₀ hx₀_mem).const_mul M) (h_int_gK x₀ hx₀_mem),
      MeasureTheory.integral_const_mul, (fgint ⟨x₀, hx₀_mem⟩).1, (fgint ⟨x₀, hx₀_mem⟩).2]
    linarith [hM_fx₀]
  have h_ae : (fun y => (M * f y - g y) * K (x₀, y)) =ᵐ[MeasureTheory.volume.restrict (Set.Ioo 0 1)] 0 := by
    refine (MeasureTheory.setIntegral_eq_zero_iff_of_nonneg_ae ?_
      (h_diff_cont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)).mp h_int_zero
    exact MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioo
      (fun y hy => h_diff_nonneg y (Set.Ioo_subset_Icc_self hy))
  have h_vanish_Icc : ∀ y ∈ Set.Icc (0 : ℝ) 1, (M * f y - g y) * K (x₀, y) = 0 := by
    intro y hy
    by_contra hne_y
    have hpos_y : 0 < (M * f y - g y) * K (x₀, y) :=
      lt_of_le_of_ne (h_diff_nonneg y hy) (Ne.symm hne_y)
    obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousWithinAt_iff.mp (h_diff_cont y hy) _ hpos_y
    set a : ℝ := max 0 (y - δ)
    set b : ℝ := min 1 (y + δ)
    have hab : a < b :=
      lt_min (max_lt (by norm_num) (by linarith [hy.2])) (max_lt (by linarith [hy.1]) (by linarith))
    have h_sub : Set.Ioo a b ⊆ Set.Ioo 0 1 := fun z hz =>
      ⟨lt_of_le_of_lt (le_max_left _ _) hz.1, lt_of_lt_of_le hz.2 (min_le_left _ _)⟩
    have h_pos_on : ∀ z ∈ Set.Ioo a b, (M * f z - g z) * K (x₀, z) ≠ 0 := by
      intro z hz
      have hz_mem : z ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self (h_sub hz)
      have hz_dist : dist z y < δ := by
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [hz.1, hz.2, le_max_right (0 : ℝ) (y - δ), min_le_right (1 : ℝ) (y + δ)]
      have h_lt := hδ hz_mem hz_dist
      rw [Real.dist_eq, abs_lt] at h_lt
      linarith
    have h_zero : MeasureTheory.volume.restrict (Set.Ioo 0 1) (Set.Ioo a b) = 0 :=
      MeasureTheory.measure_mono_null (fun z hz => h_pos_on z hz) h_ae
    rw [MeasureTheory.Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_left.mpr h_sub,
      Real.volume_Ioo] at h_zero
    simp only [ENNReal.ofReal_eq_zero] at h_zero
    linarith
  have hg_eq : ∀ y ∈ Set.Icc (0 : ℝ) 1, g y = M * f y := by
    intro y hy
    have h0 := h_vanish_Icc y hy
    have hKpos : K (x₀, y) > 0 := Kpos ⟨x₀, hx₀_mem⟩ ⟨y, hy⟩
    have hsub : M * f y - g y = 0 := (mul_eq_zero.mp h0).resolve_right (ne_of_gt hKpos)
    linarith
  have hM_sq : M ^ 2 = 1 := by
    have hgx₀_eq : g x₀ = M * f x₀ := hg_eq x₀ hx₀_mem
    nlinarith [hM_fx₀, hgx₀_eq, hgx₀]
  have hM_one : M = 1 := by nlinarith [hM_sq, hMpos]
  intro x
  have hx := hg_eq x.1 x.2
  rw [hM_one, one_mul] at hx
  exact hx.symm

end Thsis.Unit171
