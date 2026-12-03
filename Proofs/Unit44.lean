import Statements.PutnamBench.Putnam1966B6

open Topology Filter
open PutnamBench

namespace Thsis.Unit44

/-- Unit 44: PutnamBench.putnam_1966_b6 (Putnam 1966 B6). Prove exactly this statement; do not change it. -/
theorem proof (y : ℝ → ℝ)
(hy : Differentiable ℝ y ∧ Differentiable ℝ (deriv y))
(diffeq : deriv (deriv y) + Real.exp * y = 0)
: ∃ r s N : ℝ, ∀ x > N, r ≤ y x ∧ y x ≤ s := by
  let E : ℝ → ℝ := fun x => y x ^ 2 + Real.exp (-x) * (deriv y x) ^ 2
  have hE_deriv : ∀ x, HasDerivAt E (-Real.exp (-x) * (deriv y x) ^ 2) x := by
    intro x
    have hy1 : HasDerivAt y (deriv y x) x := (hy.1 x).hasDerivAt
    have hy2 : HasDerivAt (deriv y) (deriv (deriv y) x) x := (hy.2 x).hasDerivAt
    have hexp : HasDerivAt (fun t => Real.exp (-t)) (Real.exp (-x) * (-1)) x :=
      (hasDerivAt_neg x).exp
    have h_pow1 : HasDerivAt (fun t => y t ^ 2) (2 * y x ^ 1 * deriv y x) x := hy1.pow 2
    have h_pow2 : HasDerivAt (fun t => (deriv y t) ^ 2)
        (2 * (deriv y x) ^ 1 * deriv (deriv y) x) x := hy2.pow 2
    have h_mul := hexp.fun_mul h_pow2
    have h_add := h_pow1.fun_add h_mul
    have hd : deriv (deriv y) x = -Real.exp x * y x := by
      have h0 := congr_fun diffeq x
      simp only [Pi.add_apply, Pi.mul_apply, Pi.zero_apply] at h0
      linarith
    have h_exp_inv : Real.exp (-x) * Real.exp x = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have h_deriv_eq : 2 * y x ^ 1 * deriv y x +
        (Real.exp (-x) * (-1) * (deriv y x) ^ 2 +
          Real.exp (-x) * (2 * (deriv y x) ^ 1 * deriv (deriv y) x)) =
        -Real.exp (-x) * (deriv y x) ^ 2 := by
      rw [hd, pow_one, pow_one]
      have h1 : Real.exp (-x) * (2 * deriv y x * (-Real.exp x * y x)) =
          -(2 * y x * deriv y x) * (Real.exp (-x) * Real.exp x) := by ring
      rw [h1, h_exp_inv]
      ring
    rw [h_deriv_eq] at h_add
    exact h_add
  have hE_diff : Differentiable ℝ E := fun x => (hE_deriv x).differentiableAt
  have hE_anti : Antitone E := by
    apply antitone_of_deriv_nonpos hE_diff
    intro x
    rw [(hE_deriv x).deriv]
    have : 0 ≤ Real.exp (-x) * (deriv y x) ^ 2 := by positivity
    linarith
  let M := Real.sqrt (E 0)
  refine ⟨-M, M, 0, ?_⟩
  intro x hx
  have hEx : E x ≤ E 0 := hE_anti hx.le
  have hy_sq : y x ^ 2 ≤ E x := by
    dsimp only [E]
    have : 0 ≤ Real.exp (-x) * (deriv y x) ^ 2 := by positivity
    linarith
  have hE0_nn : 0 ≤ E 0 := by
    dsimp only [E]
    positivity
  have hM_sq : M ^ 2 = E 0 := Real.sq_sqrt hE0_nn
  have h_sq_le : y x ^ 2 ≤ M ^ 2 := by linarith
  exact abs_le_of_sq_le_sq' h_sq_le (Real.sqrt_nonneg _)

end Thsis.Unit44

