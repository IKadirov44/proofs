import Statements.PutnamBench.Putnam1986A5

open Topology PutnamBench

namespace Thsis.Unit142

private lemma poincare_fderiv (n : ℕ) (h : Fin n → (Fin n → ℝ) → ℝ)
    (hh_diff : ∀ i, ContDiff ℝ 2 (h i))
    (hh_symm : ∀ i j : Fin n, ∀ x : Fin n → ℝ,
      fderiv ℝ (h i) x (Pi.single j 1) = fderiv ℝ (h j) x (Pi.single i 1))
    (g : (Fin n → ℝ) → ℝ)
    (hg : g = fun x => -∫ t in (0 : ℝ)..1, ∑ j : Fin n, x j * h j (t • x))
    (i : Fin n) (x₀ : Fin n → ℝ) :
    fderiv ℝ g x₀ (Pi.single i 1) = -h i x₀ := by
  let F : (Fin n → ℝ) → ℝ → ℝ := fun x t => -∑ j : Fin n, x j * h j (t • x)
  let F' : (Fin n → ℝ) → ℝ → ((Fin n → ℝ) →L[ℝ] ℝ) := fun x t =>
    -∑ j : Fin n, ((h j (t • x)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) j +
      (x j * t) • (fderiv ℝ (h j) (t • x)))
  have hF'_cont : Continuous (fun p : (Fin n → ℝ) × ℝ => F' p.1 p.2) := by
    refine Continuous.neg (continuous_finsetSum _ (fun j _ => ?_))
    have hh_cont : Continuous (h j) := (hh_diff j).continuous
    have hh_fd_cont : Continuous (fderiv ℝ (h j)) := (hh_diff j).continuous_fderiv (by norm_num)
    have h_smul_cont : Continuous (fun p : (Fin n → ℝ) × ℝ => p.2 • p.1) :=
      continuous_snd.smul continuous_fst
    refine (hh_cont.comp h_smul_cont).smul continuous_const |>.add ?_
    have h_proj_cont : Continuous (fun p : (Fin n → ℝ) × ℝ => p.1 j * p.2) :=
      (continuous_apply j |>.comp continuous_fst).mul continuous_snd
    exact h_proj_cont.smul (hh_fd_cont.comp h_smul_cont)
  let s : Set (Fin n → ℝ) := Metric.closedBall x₀ 1
  have hs_nhds : s ∈ 𝓝 x₀ := Metric.closedBall_mem_nhds x₀ zero_lt_one
  have hs_comp : IsCompact (s ×ˢ Set.Icc (0 : ℝ) 1) :=
    (isCompact_closedBall x₀ 1).prod isCompact_Icc
  have h_bdd : BddAbove ((fun p : (Fin n → ℝ) × ℝ => ‖F' p.1 p.2‖) '' (s ×ˢ Set.Icc (0 : ℝ) 1)) :=
    (hs_comp.image hF'_cont.norm).bddAbove
  rcases h_bdd with ⟨M, hM⟩
  have hF_meas : ∀ᶠ x in 𝓝 x₀,
      MeasureTheory.AEStronglyMeasurable (F x) (MeasureTheory.volume.restrict (Set.uIoc 0 1)) := by
    filter_upwards with x
    refine Continuous.aestronglyMeasurable ?_
    refine Continuous.neg (continuous_finsetSum _ (fun j _ => ?_))
    exact continuous_const.mul (((hh_diff j).continuous).comp (continuous_id.smul continuous_const))
  have hF_int : IntervalIntegrable (F x₀) MeasureTheory.volume 0 1 := by
    refine Continuous.intervalIntegrable ?_ 0 1
    refine Continuous.neg (continuous_finsetSum _ (fun j _ => ?_))
    exact continuous_const.mul (((hh_diff j).continuous).comp (continuous_id.smul continuous_const))
  have hF'_meas :
      MeasureTheory.AEStronglyMeasurable (F' x₀) (MeasureTheory.volume.restrict (Set.uIoc 0 1)) :=
    (hF'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have h_bound : ∀ᵐ t ∂MeasureTheory.volume, t ∈ Set.uIoc 0 1 → ∀ x ∈ s, ‖F' x t‖ ≤ M := by
    filter_upwards with t ht x hx
    rw [Set.uIoc_of_le zero_le_one] at ht
    exact hM ⟨(x, t), ⟨hx, ht.1.le, ht.2⟩, rfl⟩
  have h_diff : ∀ᵐ t ∂MeasureTheory.volume, t ∈ Set.uIoc 0 1 → ∀ x ∈ s,
      HasFDerivAt (fun x => F x t) (F' x t) x := by
    filter_upwards with t _ x _
    refine (HasFDerivAt.fun_sum (fun j _ => ?_)).neg
    have h_proj : HasFDerivAt (fun y : Fin n → ℝ => y j)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) j) x :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) j).hasFDerivAt
    have h_smul : HasFDerivAt (fun y : Fin n → ℝ => t • y)
        (t • ContinuousLinearMap.id ℝ (Fin n → ℝ)) x :=
      (t • ContinuousLinearMap.id ℝ (Fin n → ℝ)).hasFDerivAt
    have h_hj : HasFDerivAt (fun y : Fin n → ℝ => h j (t • y))
        ((fderiv ℝ (h j) (t • x)).comp (t • ContinuousLinearMap.id ℝ (Fin n → ℝ))) x :=
      (((hh_diff j).differentiable (by norm_num)).differentiableAt.hasFDerivAt).comp x h_smul
    refine (h_proj.mul h_hj).congr_fderiv ?_
    ext v
    simp [add_apply, smul_apply, ContinuousLinearMap.proj_apply]
    ring
  have h_int_deriv := intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    hs_nhds hF_meas hF_int hF'_meas h_bound intervalIntegrable_const h_diff
  have h_g_eq : g = fun x => ∫ t in (0 : ℝ)..1, F x t := by
    rw [hg]
    ext x
    exact (intervalIntegral.integral_neg).symm
  have hg_fd : fderiv ℝ g x₀ = ∫ t in (0 : ℝ)..1, F' x₀ t := by
    rw [h_g_eq, h_int_deriv.fderiv]
  rw [hg_fd]
  have hF'_int : IntervalIntegrable (F' x₀) MeasureTheory.volume 0 1 :=
    (hF'_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1
  rw [ContinuousLinearMap.intervalIntegral_apply hF'_int (Pi.single i 1)]
  have h_integrand : ∀ t : ℝ, F' x₀ t (Pi.single i 1) = -(h i (t • x₀) + t * fderiv ℝ (h i) (t • x₀) x₀) := by
    intro t
    dsimp [F']
    rw [neg_apply]
    congr 1
    simp only [sum_apply, add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.proj_apply, Pi.single_apply]
    rw [Finset.sum_add_distrib]
    have h1 : ∑ j : Fin n, h j (t • x₀) * (if j = i then (1 : ℝ) else 0) = h i (t • x₀) := by
      simp [Finset.sum_ite_eq']
    have h2 : ∑ j : Fin n, (x₀ j * t) * fderiv ℝ (h j) (t • x₀) (Pi.single i 1) =
        t * fderiv ℝ (h i) (t • x₀) x₀ := by
      have h_swap : ∑ j : Fin n, (x₀ j * t) * fderiv ℝ (h j) (t • x₀) (Pi.single i 1) =
          t * ∑ j : Fin n, x₀ j * fderiv ℝ (h i) (t • x₀) (Pi.single j 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [hh_symm j i (t • x₀)]
        ring
      rw [h_swap]
      congr 1
      have h_lin : ∑ j : Fin n, x₀ j * fderiv ℝ (h i) (t • x₀) (Pi.single j 1) =
          fderiv ℝ (h i) (t • x₀) (∑ j : Fin n, x₀ j • Pi.single j 1) := by
        rw [map_sum]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [map_smul, smul_eq_mul]
      rw [h_lin]
      congr 1
      ext k
      simp [Finset.sum_apply, Pi.single_apply]
    rw [h1, h2]
  simp_rw [h_integrand, intervalIntegral.integral_neg]
  congr 1
  have h_ftc : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => s * h i (s • x₀)) (h i (t • x₀) + t * fderiv ℝ (h i) (t • x₀) x₀) t := by
    intro t _
    have h_id : HasDerivAt (fun s : ℝ => s) 1 t := hasDerivAt_id t
    have h_smul : HasDerivAt (fun s : ℝ => s • x₀) x₀ t := by
      simpa using (hasDerivAt_id t).smul_const x₀
    have h_comp : HasDerivAt (fun s : ℝ => h i (s • x₀)) (fderiv ℝ (h i) (t • x₀) x₀) t :=
      (((hh_diff i).differentiable (by norm_num)).differentiableAt.hasFDerivAt).comp_hasDerivAt t h_smul
    refine (h_id.mul h_comp).congr_deriv ?_
    ring
  have h_int_deriv_t : IntervalIntegrable (fun t : ℝ => h i (t • x₀) + t * fderiv ℝ (h i) (t • x₀) x₀)
      MeasureTheory.volume 0 1 := by
    refine Continuous.intervalIntegrable ?_ 0 1
    have hh_cont : Continuous (h i) := (hh_diff i).continuous
    have hh_fd_cont : Continuous (fderiv ℝ (h i)) := (hh_diff i).continuous_fderiv (by norm_num)
    exact (hh_cont.comp (continuous_id.smul continuous_const)).add
      (continuous_id.mul ((hh_fd_cont.comp (continuous_id.smul continuous_const)).clm_apply continuous_const))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h_ftc h_int_deriv_t]
  simp

/-- Unit 142: PutnamBench.putnam_1986_a5 (Putnam 1986 A5). Prove exactly this statement; do not change it. -/
theorem proof (n : ℕ) (hn : 1 ≤ n)
  (f : Fin n → ((Fin n → ℝ) → ℝ))
  (hf : ∀ i, ContDiff ℝ 2 (f i))
  (C : Fin n → Fin n → ℝ)
  (hf' : ∀ i j : Fin n, ∀ x : Fin n → ℝ, fderiv ℝ (f i) x (Pi.single j 1) - fderiv ℝ (f j) x (Pi.single i 1) = C i j)
  : ∃ g : (Fin n → ℝ) → ℝ, ∀ i : Fin n, IsLinearMap ℝ (λ x ↦ f i x + fderiv ℝ g x (Pi.single i 1)) := by
  have hC_skew : ∀ i j : Fin n, C j i = -C i j := by
    intro i j
    have h1 := hf' i j 0
    have h2 := hf' j i 0
    linarith
  let L : Fin n → (Fin n → ℝ) →L[ℝ] ℝ := fun i =>
    (1 / 2 : ℝ) • ∑ j : Fin n, C i j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) j
  let h : Fin n → ((Fin n → ℝ) → ℝ) := fun i x => f i x - L i x
  have hh_diff : ∀ i, ContDiff ℝ 2 (h i) := fun i => (hf i).sub (L i).contDiff
  have hh_symm : ∀ i j : Fin n, ∀ x : Fin n → ℝ,
      fderiv ℝ (h i) x (Pi.single j 1) = fderiv ℝ (h j) x (Pi.single i 1) := by
    intro i j x
    have hf_d : ∀ k, DifferentiableAt ℝ (f k) x :=
      fun k => ((hf k).differentiable (by norm_num)).differentiableAt
    have hL_fderiv : ∀ k, fderiv ℝ (fun y => L k y) x = L k :=
      fun k => (L k).hasFDerivAt.fderiv
    have hh_fderiv : ∀ k, fderiv ℝ (h k) x = fderiv ℝ (f k) x - L k := by
      intro k
      have h_sub : h k = f k - (fun y => L k y) := rfl
      rw [h_sub, fderiv_sub (hf_d k) (L k).differentiableAt, hL_fderiv k]
    rw [hh_fderiv i, hh_fderiv j]
    simp only [sub_apply]
    have hL_ij : L i (Pi.single j 1) = (1 / 2 : ℝ) * C i j := by
      simp [L, smul_apply, sum_apply, ContinuousLinearMap.proj_apply, Pi.single_apply]
    have hL_ji : L j (Pi.single i 1) = (1 / 2 : ℝ) * C j i := by
      simp [L, smul_apply, sum_apply, ContinuousLinearMap.proj_apply, Pi.single_apply]
    rw [hL_ij, hL_ji, hC_skew i j]
    have h_eq := hf' i j x
    linarith
  let g : (Fin n → ℝ) → ℝ := fun x => -∫ t in (0 : ℝ)..1, ∑ j : Fin n, x j * h j (t • x)
  refine ⟨g, fun i => ?_⟩
  have h_eq_L : (fun x : Fin n → ℝ => f i x + fderiv ℝ g x (Pi.single i 1)) = L i := by
    ext x
    rw [poincare_fderiv n h hh_diff hh_symm g rfl i x]
    dsimp [h]
    ring
  rw [h_eq_L]
  exact (L i).isLinear

end Thsis.Unit142
