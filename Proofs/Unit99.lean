import Statements.PutnamBench.Putnam1973B2

open Nat Set MeasureTheory Topology Filter
open PutnamBench

namespace Thsis.Unit99

/-- Unit 99: PutnamBench.putnam_1973_b2 (Putnam 1973 B2). Prove exactly this statement; do not change it. -/
theorem proof (z : ℂ)
(hzrat : ∃ q1 q2 : ℚ, z.re = q1 ∧ z.im = q2)
(hznorm : ‖z‖ = 1)
: ∀ n : ℤ, ∃ q : ℚ, ‖z^(2*n) - 1‖ = q := by
  have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hznorm]; norm_num)
  have hz_mul_conj : z * starRingEnd ℂ z = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hznorm]
    norm_num
  have hz_inv : z⁻¹ = starRingEnd ℂ z :=
    (eq_inv_of_mul_eq_one_right hz_mul_conj).symm
  have h_rat_nat : ∀ (w : ℂ), (∃ a b : ℚ, w.re = a ∧ w.im = b) →
      ∀ k : ℕ, ∃ a b : ℚ, (w ^ k).re = a ∧ (w ^ k).im = b := by
    intro w hw k
    induction k with
    | zero => exact ⟨1, 0, by simp⟩
    | succ k ih =>
      obtain ⟨a1, b1, ha1, hb1⟩ := hw
      obtain ⟨a2, b2, ha2, hb2⟩ := ih
      refine ⟨a2 * a1 - b2 * b1, a2 * b1 + b2 * a1, ?_, ?_⟩
      · rw [pow_succ, Complex.mul_re, ha1, hb1, ha2, hb2]; push_cast; ring
      · rw [pow_succ, Complex.mul_im, ha1, hb1, ha2, hb2]; push_cast; ring
  have h_rat_zpow : ∀ n : ℤ, ∃ a b : ℚ, (z ^ n).re = a ∧ (z ^ n).im = b := by
    intro n
    cases n with
    | ofNat k => exact h_rat_nat z hzrat k
    | negSucc k =>
      rw [zpow_negSucc, ← inv_pow, hz_inv]
      obtain ⟨q1, q2, hq1, hq2⟩ := hzrat
      exact h_rat_nat (starRingEnd ℂ z) ⟨q1, -q2, by simp [hq1], by simp [hq2]⟩ (k + 1)
  intro n
  obtain ⟨a, b, _, hb⟩ := h_rat_zpow n
  refine ⟨|2 * b|, ?_⟩
  have h_fac : z ^ (2 * n) - 1 = z ^ n * (z ^ n - starRingEnd ℂ (z ^ n)) := by
    rw [mul_sub, ← zpow_add₀ hz_ne, show n + n = 2 * n by ring, map_zpow₀, ← hz_inv,
      inv_zpow, mul_inv_cancel₀ (zpow_ne_zero n hz_ne)]
  have h_sub : z ^ n - starRingEnd ℂ (z ^ n) = ((2 * (z ^ n).im : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.conj_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    · simp only [Complex.sub_im, Complex.conj_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
  rw [h_fac, h_sub, norm_mul, norm_zpow, hznorm, one_zpow, one_mul,
    norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one, hb]
  push_cast
  rfl

end Thsis.Unit99

