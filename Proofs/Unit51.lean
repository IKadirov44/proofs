import Statements.PutnamBench.Putnam1967B3

open Nat Topology Filter
open PutnamBench

namespace Thsis.Unit51

/-- Unit 51: PutnamBench.putnam_1967_b3 (Putnam 1967 B3). Prove exactly this statement; do not change it. -/
theorem proof (f g : ℝ → ℝ)
(fgcont : Continuous f ∧ Continuous g)
(fgperiod : Function.Periodic f 1 ∧ Function.Periodic g 1)
: Tendsto (fun n : ℤ => ∫ x in Set.Ioo 0 1, f x * g (n * x)) atTop (𝓝 ((∫ x in Set.Ioo 0 1, f x) * (∫ x in Set.Ioo 0 1, g x))) := by
  open MeasureTheory in
  have hIoo_eq : ∀ h : ℝ → ℝ, ∫ x in Set.Ioo (0 : ℝ) 1, h x = ∫ x in (0 : ℝ)..1, h x := by
    intro h
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), integral_Ioc_eq_integral_Ioo]
  simp_rw [hIoo_eq]
  -- Bound |g x| ≤ M for all x : ℝ using compactness on [0, 1] and 1-periodicity
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn (fgcont.2.continuousOn (s := Set.Icc 0 1))
  set M : ℝ := max M₀ 0 + 1
  have hM_pos : 0 < M := by dsimp [M]; positivity
  have hg_bound : ∀ y : ℝ, |g y| ≤ M := by
    intro y
    have hfract : Int.fract y ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨Int.fract_nonneg y, le_of_lt (Int.fract_lt_one y)⟩
    have hper : g y = g (Int.fract y) := by
      have h1 : y = Int.fract y + (⌊y⌋ : ℝ) * 1 := by
        rw [mul_one, Int.fract_add_floor]
      conv_lhs => rw [h1]
      exact fgperiod.2.int_mul ⌊y⌋ (Int.fract y)
    rw [hper]
    have hbd := hM₀ (Int.fract y) hfract
    rw [Real.norm_eq_abs] at hbd
    have hle : M₀ ≤ M := by dsimp [M]; linarith [le_max_left M₀ 0]
    linarith
  have hg_int_bound : |∫ u in (0 : ℝ)..1, g u| ≤ M := by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (f := g) (C := M) (fun u _ => by rw [Real.norm_eq_abs]; exact hg_bound u)
    simpa [Real.norm_eq_abs] using h1
  -- Uniform continuity of f on [0, 1]
  have hf_uc : UniformContinuousOn f (Set.Icc 0 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous fgcont.1.continuousOn
  rw [Metric.uniformContinuousOn_iff] at hf_uc
  rw [Metric.tendsto_atTop]
  intro ε hε
  set ε₁ : ℝ := ε / (3 * M)
  have hε₁_pos : 0 < ε₁ := div_pos hε (by linarith)
  obtain ⟨δ, hδ_pos, hδ⟩ := hf_uc ε₁ hε₁_pos
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / δ)
  refine ⟨(max N₀ 1 : ℕ), fun n hn => ?_⟩
  set N : ℕ := n.toNat
  have hN_eq : (N : ℤ) = n := Int.toNat_of_nonneg (by omega)
  have hN_r : (N : ℝ) = (n : ℝ) := by exact_mod_cast hN_eq
  have hN_ge : max N₀ 1 ≤ N := by omega
  have hN_pos_nat : 0 < N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos_nat
  have hN_ne : (N : ℝ) ≠ 0 := ne_of_gt hN_pos
  have h1N_lt_δ : 1 / (N : ℝ) < δ := by
    have h1 : 1 / δ < (N : ℝ) := lt_of_lt_of_le hN₀ (by exact_mod_cast le_trans (le_max_left _ _) hN_ge)
    rw [div_lt_iff₀ hN_pos]
    rw [div_lt_iff₀ hδ_pos] at h1
    linarith
  let pts : ℕ → ℝ := fun k => (k : ℝ) / (N : ℝ)
  have hpts0 : pts 0 = 0 := by simp [pts]
  have hptsN : pts N = 1 := by dsimp [pts]; exact div_self hN_ne
  -- Split ∫ x in 0..1, f x * g (N * x) over the N subintervals
  have hsplit_fg : ∫ x in (0 : ℝ)..1, f x * g ((n : ℝ) * x) =
      ∑ k ∈ Finset.range N, ∫ x in pts k..pts (k + 1), f x * g ((N : ℝ) * x) := by
    rw [← hN_r, ← hpts0, ← hptsN]
    symm
    apply intervalIntegral.sum_integral_adjacent_intervals
    intro k _
    exact (fgcont.1.mul (fgcont.2.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
  have hsplit_f : ∫ x in (0 : ℝ)..1, f x =
      ∑ k ∈ Finset.range N, ∫ x in pts k..pts (k + 1), f x := by
    rw [← hpts0, ← hptsN]
    symm
    apply intervalIntegral.sum_integral_adjacent_intervals
    intro k _
    exact fgcont.1.intervalIntegrable _ _
  -- Compute ∫ x in pts k..pts (k+1), g (N * x) = (1 / N) * ∫ u in 0..1, g u
  have hg_sub : ∀ k : ℕ, ∫ x in pts k..pts (k + 1), g ((N : ℝ) * x) =
      (1 / (N : ℝ)) * ∫ u in (0 : ℝ)..1, g u := by
    intro k
    have hmul := intervalIntegral.integral_comp_mul_left (a := pts k) (b := pts (k + 1)) (c := (N : ℝ)) g hN_ne
    have h1 : (N : ℝ) * pts k = (k : ℝ) := by dsimp [pts]; field_simp [hN_ne]
    have h2 : (N : ℝ) * pts (k + 1) = (k : ℝ) + 1 := by dsimp [pts]; push_cast; field_simp [hN_ne]
    rw [h1, h2] at hmul
    have hshift : ∫ u in (k : ℝ)..(k : ℝ) + 1, g u = ∫ u in (0 : ℝ)..1, g u := by
      have h3 := intervalIntegral.integral_comp_add_right g (k : ℝ) (a := (0 : ℝ)) (b := 1)
      simp only [zero_add] at h3
      have hper : (fun u => g (u + (k : ℝ))) = g := by
        ext u
        have := fgperiod.2.nat_mul k u
        simpa using this
      rw [hper, add_comm (1 : ℝ) (k : ℝ)] at h3
      exact h3.symm
    rw [hmul, hshift, smul_eq_mul, one_div]
  -- Bound the error on each subinterval
  have hsub_err1 : ∀ k ∈ Finset.range N,
      |(∫ x in pts k..pts (k + 1), f x * g ((N : ℝ) * x)) -
        f (pts k) * ((1 / (N : ℝ)) * ∫ u in (0 : ℝ)..1, g u)| ≤ (1 / (N : ℝ)) * (ε₁ * M) := by
    intro k hk
    have hkN : k < N := Finset.mem_range.mp hk
    rw [← hg_sub k, ← intervalIntegral.integral_const_mul]
    have hint1 : IntervalIntegrable (fun x => f x * g ((N : ℝ) * x)) volume (pts k) (pts (k + 1)) :=
      (fgcont.1.mul (fgcont.2.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
    have hint2 : IntervalIntegrable (fun x => f (pts k) * g ((N : ℝ) * x)) volume (pts k) (pts (k + 1)) :=
      (continuous_const.mul (fgcont.2.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
    rw [← intervalIntegral.integral_sub hint1 hint2]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := pts k) (b := pts (k + 1))
      (f := fun x => f x * g ((N : ℝ) * x) - f (pts k) * g ((N : ℝ) * x))
      (C := ε₁ * M) ?_
    · have hlen : |pts (k + 1) - pts k| = 1 / (N : ℝ) := by
        dsimp [pts]
        have : ((k + 1 : ℕ) : ℝ) / (N : ℝ) - (k : ℝ) / (N : ℝ) = 1 / (N : ℝ) := by
          push_cast; field_simp [hN_ne]; ring
        rw [this, abs_of_pos (one_div_pos.mpr hN_pos)]
      rw [Real.norm_eq_abs, hlen] at hbd
      linarith
    · intro x hx
      rw [Set.uIoc_of_le (by dsimp [pts]; gcongr; norm_cast; omega : pts k ≤ pts (k + 1))] at hx
      have hx_Icc : x ∈ Set.Icc (0 : ℝ) 1 := by
        constructor
        · have : (0 : ℝ) ≤ pts k := by dsimp [pts]; positivity
          linarith [hx.1]
        · have : pts (k + 1) ≤ 1 := by
            dsimp [pts]; rw [div_le_one hN_pos]; exact_mod_cast hkN
          linarith [hx.2]
      have hpk_Icc : pts k ∈ Set.Icc (0 : ℝ) 1 := by
        constructor
        · dsimp [pts]; positivity
        · dsimp [pts]; rw [div_le_one hN_pos]; exact_mod_cast (le_of_lt hkN)
      have hdist_x : dist x (pts k) < δ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hx.1)]
        have hlen : pts (k + 1) - pts k = 1 / (N : ℝ) := by
          dsimp [pts]; push_cast; field_simp [hN_ne]; ring
        linarith [hx.2]
      have hf_diff : |f x - f (pts k)| < ε₁ := by
        have := hδ x hx_Icc (pts k) hpk_Icc hdist_x
        rwa [Real.dist_eq] at this
      rw [Real.norm_eq_abs, ← sub_mul, abs_mul]
      exact mul_le_mul (le_of_lt hf_diff) (hg_bound _) (abs_nonneg _) (le_of_lt hε₁_pos)
  have hsub_err2 : ∀ k ∈ Finset.range N,
      |(1 / (N : ℝ)) * f (pts k) - ∫ x in pts k..pts (k + 1), f x| ≤ (1 / (N : ℝ)) * ε₁ := by
    intro k hk
    have hkN : k < N := Finset.mem_range.mp hk
    have hconst : (1 / (N : ℝ)) * f (pts k) = ∫ _x in pts k..pts (k + 1), f (pts k) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      have hlen : pts (k + 1) - pts k = 1 / (N : ℝ) := by
        dsimp [pts]; push_cast; field_simp [hN_ne]; ring
      rw [hlen]
    rw [hconst, ← intervalIntegral.integral_sub intervalIntegrable_const (fgcont.1.intervalIntegrable _ _)]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := pts k) (b := pts (k + 1))
      (f := fun x => f (pts k) - f x) (C := ε₁) ?_
    · have hlen : |pts (k + 1) - pts k| = 1 / (N : ℝ) := by
        dsimp [pts]
        have : ((k + 1 : ℕ) : ℝ) / (N : ℝ) - (k : ℝ) / (N : ℝ) = 1 / (N : ℝ) := by
          push_cast; field_simp [hN_ne]; ring
        rw [this, abs_of_pos (one_div_pos.mpr hN_pos)]
      rw [Real.norm_eq_abs, hlen] at hbd
      linarith
    · intro x hx
      rw [Set.uIoc_of_le (by dsimp [pts]; gcongr; norm_cast; omega : pts k ≤ pts (k + 1))] at hx
      have hx_Icc : x ∈ Set.Icc (0 : ℝ) 1 := by
        constructor
        · have : (0 : ℝ) ≤ pts k := by dsimp [pts]; positivity
          linarith [hx.1]
        · have : pts (k + 1) ≤ 1 := by
            dsimp [pts]; rw [div_le_one hN_pos]; exact_mod_cast hkN
          linarith [hx.2]
      have hpk_Icc : pts k ∈ Set.Icc (0 : ℝ) 1 := by
        constructor
        · dsimp [pts]; positivity
        · dsimp [pts]; rw [div_le_one hN_pos]; exact_mod_cast (le_of_lt hkN)
      have hdist_x : dist (pts k) x < δ := by
        rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hx.1)]
        have hlen : pts (k + 1) - pts k = 1 / (N : ℝ) := by
          dsimp [pts]; push_cast; field_simp [hN_ne]; ring
        linarith [hx.2]
      have hf_diff : |f (pts k) - f x| < ε₁ := by
        have := hδ (pts k) hpk_Icc x hx_Icc hdist_x
        rwa [Real.dist_eq] at this
      rw [Real.norm_eq_abs]
      exact le_of_lt hf_diff
  -- Sum the errors over k ∈ Finset.range N
  set R : ℝ := ∑ k ∈ Finset.range N, (1 / (N : ℝ)) * f (pts k)
  have herr1 : |(∫ x in (0 : ℝ)..1, f x * g ((n : ℝ) * x)) - R * (∫ u in (0 : ℝ)..1, g u)| ≤ ε₁ * M := by
    rw [hsplit_fg]
    have hRmul : R * (∫ u in (0 : ℝ)..1, g u) =
        ∑ k ∈ Finset.range N, f (pts k) * ((1 / (N : ℝ)) * ∫ u in (0 : ℝ)..1, g u) := by
      dsimp [R]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _; ring
    rw [hRmul, ← Finset.sum_sub_distrib]
    calc |∑ k ∈ Finset.range N, ((∫ x in pts k..pts (k + 1), f x * g ((N : ℝ) * x)) -
            f (pts k) * ((1 / (N : ℝ)) * ∫ u in (0 : ℝ)..1, g u))|
        ≤ ∑ k ∈ Finset.range N, |(∫ x in pts k..pts (k + 1), f x * g ((N : ℝ) * x)) -
            f (pts k) * ((1 / (N : ℝ)) * ∫ u in (0 : ℝ)..1, g u)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.range N, (1 / (N : ℝ)) * (ε₁ * M) := Finset.sum_le_sum hsub_err1
      _ = ε₁ * M := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            field_simp [hN_ne]
  have herr2 : |R - ∫ x in (0 : ℝ)..1, f x| ≤ ε₁ := by
    rw [hsplit_f]
    dsimp [R]
    rw [← Finset.sum_sub_distrib]
    calc |∑ k ∈ Finset.range N, ((1 / (N : ℝ)) * f (pts k) - ∫ x in pts k..pts (k + 1), f x)|
        ≤ ∑ k ∈ Finset.range N, |(1 / (N : ℝ)) * f (pts k) - ∫ x in pts k..pts (k + 1), f x| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.range N, (1 / (N : ℝ)) * ε₁ := Finset.sum_le_sum hsub_err2
      _ = ε₁ := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            field_simp [hN_ne]
  rw [Real.dist_eq]
  have htri : |(∫ x in (0 : ℝ)..1, f x * g ((n : ℝ) * x)) - (∫ x in (0 : ℝ)..1, f x) * (∫ u in (0 : ℝ)..1, g u)| ≤
      |(∫ x in (0 : ℝ)..1, f x * g ((n : ℝ) * x)) - R * (∫ u in (0 : ℝ)..1, g u)| +
      |R - ∫ x in (0 : ℝ)..1, f x| * |∫ u in (0 : ℝ)..1, g u| := by
    rw [← abs_mul, sub_mul]
    exact abs_sub_le _ (R * ∫ u in (0 : ℝ)..1, g u) _
  have hprod_err : |R - ∫ x in (0 : ℝ)..1, f x| * |∫ u in (0 : ℝ)..1, g u| ≤ ε₁ * M :=
    mul_le_mul herr2 hg_int_bound (abs_nonneg _) (le_of_lt hε₁_pos)
  have h2ε₁M : 2 * (ε₁ * M) < ε := by
    have hM_ne : M ≠ 0 := ne_of_gt hM_pos
    have : ε₁ * M = ε / 3 := by dsimp [ε₁]; field_simp [hM_ne]
    linarith
  linarith

end Thsis.Unit51

