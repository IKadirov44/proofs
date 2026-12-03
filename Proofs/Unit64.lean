import Statements.PutnamBench.Putnam1969A5

open Matrix Filter Topology Set Nat
open PutnamBench

namespace Thsis.Unit64

/-- Unit 64: PutnamBench.putnam_1969_a5 (Putnam 1969 A5). Prove exactly this statement; do not change it. -/
theorem proof (x0 y0 t : ℝ)
    (ht : 0 < t) :
    x0 = y0 ↔ ∃ x y u : ℝ → ℝ,
      Differentiable ℝ x ∧
      Differentiable ℝ y ∧
      Continuous u ∧
      deriv x = - 2 • y + u ∧
      deriv y = - 2 • x + u ∧
      x 0 = x0 ∧
      y 0 = y0 ∧
      x t = 0 ∧
      y t = 0 := by
  constructor
  · rintro rfl
    let x : ℝ → ℝ := fun s => x0 * (1 - s / t)
    let u : ℝ → ℝ := fun s => -x0 / t + 2 * x s
    have hx_diff : Differentiable ℝ x := by
      intro s
      exact (((differentiableAt_id.div_const t).const_sub 1).const_mul x0)
    have hx_deriv : ∀ s, deriv x s = -x0 / t := by
      intro s
      have hd : HasDerivAt x (-x0 / t) s := by
        have h1 : HasDerivAt (fun r : ℝ => 1 - r / t) (0 - 1 / t) s :=
          (hasDerivAt_const s 1).sub ((hasDerivAt_id s).div_const t)
        have h2 : HasDerivAt (fun r : ℝ => x0 * (1 - r / t)) (x0 * (0 - 1 / t)) s := h1.const_mul x0
        have h3 : x0 * (0 - 1 / t) = -x0 / t := by ring
        rwa [h3] at h2
      exact hd.deriv
    have hu_cont : Continuous u := by
      exact continuous_const.add (continuous_const.mul hx_diff.continuous)
    refine ⟨x, x, u, hx_diff, hx_diff, hu_cont, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · ext s
      simp [hx_deriv s, u]
    · ext s
      simp [hx_deriv s, u]
    · simp [x]
    · simp [x]
    · have ht0 : t ≠ 0 := ne_of_gt ht
      simp [x, div_self ht0]
    · have ht0 : t ≠ 0 := ne_of_gt ht
      simp [x, div_self ht0]
  · rintro ⟨x, y, u, hx, hy, _, hdx, hdy, hx0, hy0, hxt, hyt⟩
    let w : ℝ → ℝ := fun s => Real.exp (-2 * s) * (x s - y s)
    have hw_diff : Differentiable ℝ w := by
      intro s
      have he : DifferentiableAt ℝ (fun r : ℝ => Real.exp (-2 * r)) s :=
        ((differentiableAt_id.const_mul (-2)).exp)
      exact he.mul ((hx s).sub (hy s))
    have hw_deriv : ∀ s, deriv w s = 0 := by
      intro s
      have he : HasDerivAt (fun r : ℝ => Real.exp (-2 * r)) (-2 * Real.exp (-2 * s)) s := by
        have h1 : HasDerivAt (fun r : ℝ => -2 * r) (-2 * 1) s :=
          (hasDerivAt_id s).const_mul (-2)
        simpa [mul_comm] using h1.exp
      have hz : HasDerivAt (fun r : ℝ => x r - y r) (deriv x s - deriv y s) s :=
        (hx s).hasDerivAt.sub (hy s).hasDerivAt
      have hdx_s : deriv x s = -2 * y s + u s := by
        simpa [Pi.smul_apply] using congr_fun hdx s
      have hdy_s : deriv y s = -2 * x s + u s := by
        simpa [Pi.smul_apply] using congr_fun hdy s
      have hw_has : HasDerivAt w
          (-2 * Real.exp (-2 * s) * (x s - y s) + Real.exp (-2 * s) * (deriv x s - deriv y s)) s :=
        he.mul hz
      rw [hw_has.deriv, hdx_s, hdy_s]
      ring
    have hconst := is_const_of_deriv_eq_zero hw_diff hw_deriv 0 t
    simp only [w, mul_zero, Real.exp_zero, one_mul, hx0, hy0, hxt, hyt, sub_self, mul_zero] at hconst
    linarith

end Thsis.Unit64
