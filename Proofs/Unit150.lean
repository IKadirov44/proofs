import Statements.PutnamBench.Putnam1988A5

open Set Filter Topology
open PutnamBench

namespace Thsis.Unit150

/-- Unit 150: PutnamBench.putnam_1988_a5 (Putnam 1988 A5). Prove exactly this statement; do not change it. -/
theorem proof : (∃ f : ℝ → ℝ, (∀ x > 0, f (f x) = 6 * x - f x ∧ f x > 0) ∧ (∀ g : ℝ → ℝ, (∀ x > 0, g (g x) = 6 * x - g x ∧ g x > 0) → (∀ x > 0, f x = g x))) := by
  refine ⟨fun x => 2 * x, ?_, ?_⟩
  · intro x hx
    constructor <;> linarith
  · intro g hg x hx
    let a : ℕ → ℝ := fun n => g^[n] x
    have ha_pos : ∀ n : ℕ, 0 < a n := by
      intro n
      induction n with
      | zero => exact hx
      | succ n ih =>
        rw [show a (n + 1) = g (a n) from Function.iterate_succ_apply' g n x]
        exact (hg (a n) ih).2
    have ha_rec : ∀ n : ℕ, a (n + 2) = 6 * a n - a (n + 1) := by
      intro n
      have h1 : a (n + 1) = g (a n) := Function.iterate_succ_apply' g n x
      have h2 : a (n + 2) = g (a (n + 1)) := Function.iterate_succ_apply' g (n + 1) x
      rw [h2, h1]
      exact (hg (a n) (ha_pos n)).1
    let A : ℝ := (a 1 + 3 * a 0) / 5
    let B : ℝ := (2 * a 0 - a 1) / 5
    have ha_formula : ∀ n : ℕ, a n = A * 2 ^ n + B * (-3) ^ n := by
      intro n
      induction n using Nat.strong_induction_on with
      | h n ih =>
        match n with
        | 0 => dsimp [A, B]; ring
        | 1 => dsimp [A, B]; ring
        | n + 2 =>
          rw [ha_rec n, ih n (by omega), ih (n + 1) (by omega)]
          ring
    have hB_zero : B = 0 := by
      have h_tend : Tendsto (fun n : ℕ => A * (2 / 3 : ℝ) ^ n) atTop (𝓝 0) := by
        have h_pow : Tendsto (fun n : ℕ => (2 / 3 : ℝ) ^ n) atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
        simpa using h_pow.const_mul A
      by_contra hB_ne
      rcases lt_or_gt_of_ne hB_ne with hB_neg | hB_pos
      · rcases Metric.tendsto_atTop.mp h_tend (-B) (neg_pos.mpr hB_neg) with ⟨N, hN⟩
        have h_le := hN (2 * N) (by omega)
        rw [Real.dist_eq, sub_zero] at h_le
        have h_pos_n := ha_pos (2 * N)
        rw [ha_formula (2 * N)] at h_pos_n
        have h_div : 0 < A * (2 / 3 : ℝ) ^ (2 * N) + B := by
          have h3_pos : (0 : ℝ) < 3 ^ (2 * N) := by positivity
          have h_eq : A * (2 / 3 : ℝ) ^ (2 * N) + B = (A * 2 ^ (2 * N) + B * (-3) ^ (2 * N)) / 3 ^ (2 * N) := by
            have h_even : (-3 : ℝ) ^ (2 * N) = 3 ^ (2 * N) := by
              rw [pow_mul, neg_sq, ← pow_mul]
            rw [h_even, div_pow, add_div, mul_div_assoc', mul_div_cancel_right₀ _ h3_pos.ne']
          rw [h_eq]
          exact div_pos h_pos_n h3_pos
        linarith [abs_lt.mp h_le]
      · rcases Metric.tendsto_atTop.mp h_tend B hB_pos with ⟨N, hN⟩
        have h_le := hN (2 * N + 1) (by omega)
        rw [Real.dist_eq, sub_zero] at h_le
        have h_pos_n := ha_pos (2 * N + 1)
        rw [ha_formula (2 * N + 1)] at h_pos_n
        have h_div : 0 < A * (2 / 3 : ℝ) ^ (2 * N + 1) - B := by
          have h3_pos : (0 : ℝ) < 3 ^ (2 * N + 1) := by positivity
          have h_eq : A * (2 / 3 : ℝ) ^ (2 * N + 1) - B =
              (A * 2 ^ (2 * N + 1) + B * (-3) ^ (2 * N + 1)) / 3 ^ (2 * N + 1) := by
            have h_odd : (-3 : ℝ) ^ (2 * N + 1) = -(3 ^ (2 * N + 1)) := by
              rw [pow_succ, pow_mul, neg_sq, ← pow_mul]
              ring
            rw [h_odd, div_pow, sub_eq_add_neg, add_div, mul_div_assoc',
                mul_neg, neg_div, mul_div_cancel_right₀ _ h3_pos.ne']
          rw [h_eq]
          exact div_pos h_pos_n h3_pos
        linarith [abs_lt.mp h_le]
    have h_eq_a : 2 * a 0 = a 1 := by
      dsimp [B] at hB_zero
      linarith
    have ha0 : a 0 = x := rfl
    have ha1 : a 1 = g x := congr_fun (Function.iterate_one g) x
    linarith

end Thsis.Unit150
