import Statements.PutnamBench.Putnam1978A5

open Set Real
open PutnamBench

namespace Thsis.Unit119

private lemma concaveOn_log_sin_div :
    ConcaveOn ℝ (Ioo 0 Real.pi) (fun x => Real.log (Real.sin x / x)) := by
  let f : ℝ → ℝ := fun x => Real.log (Real.sin x / x)
  let g : ℝ → ℝ := fun x => Real.cos x / Real.sin x - x⁻¹
  have hf_deriv : ∀ x ∈ Ioo 0 Real.pi,
      HasDerivAt f (g x) x := by
    intro x hx
    have hx0 : 0 < x := hx.1
    have hxpi : x < Real.pi := hx.2
    have hsin_pos : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx0 hxpi
    have hdiv_ne : Real.sin x / x ≠ 0 := (div_pos hsin_pos hx0).ne'
    have h1 : HasDerivAt (fun t => Real.sin t / t)
        ((Real.cos x * x - Real.sin x * 1) / x ^ 2) x :=
      (Real.hasDerivAt_sin x).div (hasDerivAt_id x) hx0.ne'
    have h2 : HasDerivAt f (((Real.cos x * x - Real.sin x * 1) / x ^ 2) / (Real.sin x / x)) x :=
      h1.log hdiv_ne
    have heq : ((Real.cos x * x - Real.sin x * 1) / x ^ 2) / (Real.sin x / x) = g x := by
      dsimp only [g]
      field_simp [hx0.ne', hsin_pos.ne']
    exact heq ▸ h2
  have hf_cont : ContinuousOn f (Ioo 0 Real.pi) :=
    fun x hx => (hf_deriv x hx).continuousAt.continuousWithinAt
  have hf_diff : DifferentiableOn ℝ f (interior (Ioo 0 Real.pi)) := by
    rw [interior_Ioo]
    exact fun x hx => (hf_deriv x hx).differentiableAt.differentiableWithinAt
  have hg_eq : Set.EqOn (deriv f) g (Ioo 0 Real.pi) :=
    fun x hx => (hf_deriv x hx).deriv
  have hg_deriv : ∀ x ∈ Ioo 0 Real.pi,
      HasDerivAt g ((-Real.sin x * Real.sin x - Real.cos x * Real.cos x) / Real.sin x ^ 2 - (-(x ^ 2)⁻¹)) x := by
    intro x hx
    have hx0 : 0 < x := hx.1
    have hsin_pos : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx0 hx.2
    have h1 : HasDerivAt (fun t => Real.cos t / Real.sin t)
        ((-Real.sin x * Real.sin x - Real.cos x * Real.cos x) / Real.sin x ^ 2) x :=
      (Real.hasDerivAt_cos x).div (Real.hasDerivAt_sin x) hsin_pos.ne'
    have h2 : HasDerivAt (fun t : ℝ => t⁻¹) (-(x ^ 2)⁻¹) x :=
      hasDerivAt_inv hx0.ne'
    exact h1.sub h2
  have hf'_deriv : ∀ x ∈ Ioo 0 Real.pi,
      HasDerivAt (deriv f) ((-Real.sin x * Real.sin x - Real.cos x * Real.cos x) / Real.sin x ^ 2 - (-(x ^ 2)⁻¹)) x := by
    intro x hx
    have hev : deriv f =ᶠ[nhds x] g := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      exact hg_eq hy
    exact (hg_deriv x hx).congr_of_eventuallyEq hev
  have hf''_diff : DifferentiableOn ℝ (deriv f) (interior (Ioo 0 Real.pi)) := by
    rw [interior_Ioo]
    exact fun x hx => (hf'_deriv x hx).differentiableAt.differentiableWithinAt
  have hf''_nonpos : ∀ x ∈ interior (Ioo 0 Real.pi), deriv^[2] f x ≤ 0 := by
    rw [interior_Ioo]
    intro x hx
    change deriv (deriv f) x ≤ 0
    rw [(hf'_deriv x hx).deriv]
    have hx0 : 0 < x := hx.1
    have hsin_pos : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx0 hx.2
    have hsin_lt : Real.sin x < x := Real.sin_lt hx0
    have hsq : Real.sin x ^ 2 + Real.cos x ^ 2 = 1 := Real.sin_sq_add_cos_sq x
    have hval : (-Real.sin x * Real.sin x - Real.cos x * Real.cos x) / Real.sin x ^ 2 - (-(x ^ 2)⁻¹) =
        (Real.sin x ^ 2 - x ^ 2) / (x ^ 2 * Real.sin x ^ 2) := by
      field_simp [hx0.ne', hsin_pos.ne']
      nlinarith [hsq]
    rw [hval]
    refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
    have : Real.sin x ^ 2 ≤ x ^ 2 := by nlinarith
    linarith
  exact concaveOn_of_deriv2_nonpos (convex_Ioo 0 Real.pi) hf_cont hf_diff hf''_diff hf''_nonpos

/-- Unit 119: PutnamBench.putnam_1978_a5 (Putnam 1978 A5). Prove exactly this statement; do not change it. -/
theorem proof (n : ℕ)
(npos : n > 0)
(a : Fin n → ℝ)
(ha : ∀ i : Fin n, a i ∈ Ioo 0 Real.pi)
(μ : ℝ)
(hμ : μ = ∑ i : Fin n, a i / n)
: (∏ i : Fin n, sin (a i) / (a i) ≤ (sin μ / μ) ^ n) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast npos
  have hμ_mem : μ ∈ Ioo 0 Real.pi := by
    rw [hμ]
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, npos⟩, Finset.mem_univ _⟩
    constructor
    · refine Finset.sum_pos (fun i _ => div_pos (ha i).1 hn_pos) hne
    · calc ∑ i : Fin n, a i / (n : ℝ) < ∑ _i : Fin n, Real.pi / (n : ℝ) := by
            refine Finset.sum_lt_sum (fun i _ => div_le_div_of_nonneg_right (ha i).2.le hn_pos.le) ?_
            exact ⟨⟨0, npos⟩, Finset.mem_univ _, div_lt_div_of_pos_right (ha ⟨0, npos⟩).2 hn_pos⟩
        _ = Real.pi := by
            simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
            field_simp [hn_pos.ne']
  have hconc := concaveOn_log_sin_div
  have hw0 : ∀ i ∈ (Finset.univ : Finset (Fin n)), (0 : ℝ) ≤ 1 / (n : ℝ) :=
    fun _ _ => by positivity
  have hw1 : ∑ _i ∈ (Finset.univ : Finset (Fin n)), (1 : ℝ) / (n : ℝ) = 1 := by
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    field_simp [hn_pos.ne']
  have hjensen := hconc.le_map_sum hw0 hw1 (fun i _ => ha i)
  have hμ_eq : ∑ i : Fin n, ((1 : ℝ) / (n : ℝ)) • a i = μ := by
    rw [hμ]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp [smul_eq_mul, div_eq_mul_inv, mul_comm]
  rw [hμ_eq] at hjensen
  have hlog_le : ∑ i : Fin n, Real.log (Real.sin (a i) / a i) ≤ (n : ℝ) * Real.log (Real.sin μ / μ) := by
    have hmul := mul_le_mul_of_nonneg_left hjensen hn_pos.le
    have hlhs : (n : ℝ) * ∑ i : Fin n, ((1 : ℝ) / (n : ℝ)) • Real.log (Real.sin (a i) / a i) =
        ∑ i : Fin n, Real.log (Real.sin (a i) / a i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp [smul_eq_mul]
      field_simp [hn_pos.ne']
    linarith
  have hpos_prod : 0 < ∏ i : Fin n, Real.sin (a i) / a i := by
    refine Finset.prod_pos (fun i _ => ?_)
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi (ha i).1 (ha i).2) (ha i).1
  have hpos_rhs : 0 < (Real.sin μ / μ) ^ n := by
    refine pow_pos ?_ n
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi hμ_mem.1 hμ_mem.2) hμ_mem.1
  rw [← Real.log_le_log_iff hpos_prod hpos_rhs]
  rw [Real.log_prod (fun i _ => (div_pos (Real.sin_pos_of_pos_of_lt_pi (ha i).1 (ha i).2) (ha i).1).ne')]
  rw [Real.log_pow]
  exact hlog_le

end Thsis.Unit119
