import Statements.PutnamBench.Putnam1968A1

open PutnamBench

namespace Thsis.Unit55

/-- Unit 55: PutnamBench.putnam_1968_a1 (Putnam 1968 A1). Prove exactly this statement; do not change it. -/
theorem proof : 22/7 - Real.pi = ∫ x in (0)..1, x^4 * (1 - x)^4 / (1 + x^2) := by
  let F : ℝ → ℝ := fun x =>
    x ^ 7 / 7 - 2 / 3 * x ^ 6 + x ^ 5 - 4 / 3 * x ^ 3 + 4 * x - 4 * Real.arctan x
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (x ^ 4 * (1 - x) ^ 4 / (1 + x ^ 2)) x := by
    intro x _
    have h1 := (hasDerivAt_pow 7 x).div_const (7 : ℝ)
    have h2 := (hasDerivAt_pow 6 x).const_mul (2 / 3 : ℝ)
    have h3 := hasDerivAt_pow 5 x
    have h4 := (hasDerivAt_pow 3 x).const_mul (4 / 3 : ℝ)
    have h5 := (hasDerivAt_id x).const_mul (4 : ℝ)
    have h6 := (Real.hasDerivAt_arctan x).const_mul (4 : ℝ)
    have hall := ((((h1.sub h2).add h3).sub h4).add h5).sub h6
    refine hall.congr_deriv ?_
    have hpos : (1 + x ^ 2 : ℝ) ≠ 0 := by positivity
    simp only [Nat.cast_ofNat, Nat.reduceSub]
    field_simp
    ring
  have hcont : Continuous (fun x : ℝ => x ^ 4 * (1 - x) ^ 4 / (1 + x ^ 2)) := by
    fun_prop (disch := intro x; positivity)
  have hint : IntervalIntegrable (fun x : ℝ => x ^ 4 * (1 - x) ^ 4 / (1 + x ^ 2)) MeasureTheory.volume 0 1 :=
    hcont.intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [F, Real.arctan_one, Real.arctan_zero]
  ring

end Thsis.Unit55
