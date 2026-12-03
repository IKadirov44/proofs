import Statements.PutnamBench.Putnam1967A1

open Nat Topology Filter
open PutnamBench

namespace Thsis.Unit45

/-- Unit 45: PutnamBench.putnam_1967_a1 (Putnam 1967 A1). Prove exactly this statement; do not change it. -/
theorem proof (n : ℕ) (hn : n > 0)
(a : Set.Icc 1 n → ℝ)
(f : ℝ → ℝ)
(hf : f = (fun x : ℝ => ∑ i : Set.Icc 1 n, a i * Real.sin (i * x)))
(flesin : ∀ x : ℝ, abs (f x) ≤ abs (Real.sin x))
: abs (∑ i : Set.Icc 1 n, i * a i) ≤ 1 := by
  have hf0 : f 0 = 0 := by
    rw [hf]
    simp
  have hf_deriv : HasDerivAt f (∑ i : Set.Icc 1 n, (i : ℝ) * a i) 0 := by
    rw [hf]
    have hsum : ∀ i ∈ (Finset.univ : Finset (Set.Icc 1 n)),
        HasDerivAt (fun y : ℝ => a i * Real.sin ((i : ℝ) * y)) ((i : ℝ) * a i) 0 := by
      intro i _
      have hix : HasDerivAt (fun y : ℝ => (i : ℝ) * y) (i : ℝ) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul (i : ℝ)
      have hsin := (hix.sin).const_mul (a i)
      rw [← show a i * (Real.cos ((i : ℝ) * 0) * (i : ℝ)) = (i : ℝ) * a i by simp; ring]
      exact hsin
    simpa using HasDerivAt.fun_sum hsum
  have hf_lim : Tendsto (fun x : ℝ => |f x / x|) (𝓝[≠] 0) (𝓝 |∑ i : Set.Icc 1 n, (i : ℝ) * a i|) := by
    have hslope := hf_deriv.tendsto_slope_zero
    simp only [hf0, zero_add, sub_zero, smul_eq_mul, inv_mul_eq_div] at hslope
    exact (continuous_abs.tendsto _).comp hslope
  have hsin_lim : Tendsto (fun x : ℝ => |Real.sin x / x|) (𝓝[≠] 0) (𝓝 1) := by
    have hslope := (Real.hasDerivAt_sin 0).tendsto_slope_zero
    simp only [Real.sin_zero, Real.cos_zero, zero_add, sub_zero, smul_eq_mul, inv_mul_eq_div] at hslope
    simpa [Function.comp_def] using (continuous_abs.tendsto _).comp hslope
  have hle : ∀ᶠ x in 𝓝[≠] (0 : ℝ), |f x / x| ≤ |Real.sin x / x| := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [abs_div, abs_div]
    exact div_le_div_of_nonneg_right (flesin x) (abs_nonneg x)
  exact le_of_tendsto_of_tendsto hf_lim hsin_lim hle

end Thsis.Unit45
