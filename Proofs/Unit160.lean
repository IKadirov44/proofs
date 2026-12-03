import Statements.PutnamBench.Putnam1991B2

open Filter Topology
open PutnamBench

namespace Thsis.Unit160

/-- Unit 160: PutnamBench.putnam_1991_b2 (Putnam 1991 B2). Prove exactly this statement; do not change it. -/
theorem proof (f g : ℝ → ℝ)
  (fgnconst : ¬∃ c, f = Function.const ℝ c ∨ g = Function.const ℝ c)
  (fgdiff : Differentiable ℝ f ∧ Differentiable ℝ g)
  (fadd : ∀ x y, f (x + y) = f x * f y - g x * g y)
  (gadd : ∀ x y, g (x + y) = f x * g y + g x * f y) :
  (deriv f 0 = 0) → (∀ x, (f x) ^ 2 + (g x) ^ 2 = 1) := by
  intro hdf0
  have hf_diff := fgdiff.1
  have hg_diff := fgdiff.2
  let k : ℝ := deriv g 0
  have hdf : ∀ x, deriv f x = -k * g x := by
    intro x
    have hL : deriv (fun y => f (x + y)) 0 = deriv f x := by
      have h1 := ((hf_diff (x + 0)).hasDerivAt.comp 0 ((hasDerivAt_id 0).const_add x)).deriv
      change deriv (fun y => f (x + y)) 0 = _ at h1
      simpa [add_zero, mul_one] using h1
    have hR : deriv (fun y => f x * f y - g x * g y) 0 = -k * g x := by
      have h1 := (((hf_diff 0).hasDerivAt.const_mul (f x)).sub ((hg_diff 0).hasDerivAt.const_mul (g x))).deriv
      change deriv (fun y => f x * f y - g x * g y) 0 = _ at h1
      rw [hdf0, mul_zero, zero_sub] at h1
      simpa [k, mul_comm] using h1
    have heq : (fun y => f (x + y)) = (fun y => f x * f y - g x * g y) := funext (fadd x)
    rw [← hL, ← hR, heq]
  have hdg : ∀ x, deriv g x = k * f x := by
    intro x
    have hL : deriv (fun y => g (x + y)) 0 = deriv g x := by
      have h1 := ((hg_diff (x + 0)).hasDerivAt.comp 0 ((hasDerivAt_id 0).const_add x)).deriv
      change deriv (fun y => g (x + y)) 0 = _ at h1
      simpa [add_zero, mul_one] using h1
    have hR : deriv (fun y => f x * g y + g x * f y) 0 = k * f x := by
      have h1 := (((hg_diff 0).hasDerivAt.const_mul (f x)).add ((hf_diff 0).hasDerivAt.const_mul (g x))).deriv
      change deriv (fun y => f x * g y + g x * f y) 0 = _ at h1
      rw [hdf0, mul_zero, add_zero] at h1
      simpa [k, mul_comm] using h1
    have heq : (fun y => g (x + y)) = (fun y => f x * g y + g x * f y) := funext (gadd x)
    rw [← hL, ← hR, heq]
  let h : ℝ → ℝ := fun x => (f x) ^ 2 + (g x) ^ 2
  have hh_diff : Differentiable ℝ h := (hf_diff.pow 2).add (hg_diff.pow 2)
  have hh_deriv : ∀ x, deriv h x = 0 := by
    intro x
    have h1 := (((hf_diff x).hasDerivAt.pow 2).add ((hg_diff x).hasDerivAt.pow 2)).deriv
    change deriv h x = 2 * f x ^ (2 - 1) * deriv f x + 2 * g x ^ (2 - 1) * deriv g x at h1
    rw [h1, hdf x, hdg x]
    norm_num
    ring
  have hh_const : ∀ x, h x = h 0 := fun x => is_const_of_deriv_eq_zero hh_diff hh_deriv x 0
  have hf0_eq : f 0 = (f 0) ^ 2 - (g 0) ^ 2 := by
    have := fadd 0 0
    rw [add_zero, ← sq, ← sq] at this
    exact this
  have hg0_eq : g 0 = 2 * f 0 * g 0 := by
    have := gadd 0 0
    rw [add_zero] at this
    linarith
  have hh0 : h 0 = 1 := by
    by_cases hg0 : g 0 = 0
    · have hf0_sq : (f 0) ^ 2 = f 0 := by
        rw [hg0, zero_pow two_ne_zero, sub_zero] at hf0_eq
        exact hf0_eq.symm
      have hf0_or : f 0 = 0 ∨ f 0 = 1 := by
        have : f 0 * (f 0 - 1) = 0 := by linarith
        rcases mul_eq_zero.mp this with h0 | h1
        · exact Or.inl h0
        · exact Or.inr (by linarith)
      rcases hf0_or with hf0_0 | hf0_1
      · exfalso
        apply fgnconst
        refine ⟨0, Or.inl (funext fun x => ?_)⟩
        have hx := hh_const x
        dsimp [h] at hx
        rw [hf0_0, hg0] at hx
        simp only [Function.const_apply]
        nlinarith [sq_nonneg (f x), sq_nonneg (g x)]
      · dsimp [h]; rw [hf0_1, hg0]; norm_num
    · have hf0_half : f 0 = 1 / 2 := by
        have : (2 * f 0 - 1) * g 0 = 0 := by linarith
        rcases mul_eq_zero.mp this with h1 | h2
        · linarith
        · exact absurd h2 hg0
      exfalso
      nlinarith [sq_nonneg (g 0)]
  intro x
  rw [← hh0]
  exact hh_const x

end Thsis.Unit160
