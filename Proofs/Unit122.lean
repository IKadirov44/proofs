import Statements.PutnamBench.Putnam1978B4

open Set Real Filter Topology Polynomial
open PutnamBench

namespace Thsis.Unit122

private def step4 (x : ℤ × ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ × ℤ :=
  let (a, b, c, d) := x
  (b, c, d, b * c + b * d + c * d - a)

private lemma step4_prop (m : ℕ) :
    let (a, b, c, d) := step4^[m] (1, 1, 1, 1)
    1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ (m : ℤ) + 1 ≤ d ∧
    a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = a * b * c + a * b * d + a * c * d + b * c * d := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    rcases h_eq : step4^[m] (1, 1, 1, 1) with ⟨a, b, c, d⟩
    rw [h_eq] at ih
    rcases ih with ⟨ha, hab, hbc, hcd, hd, heq⟩
    dsimp only [step4]
    refine ⟨by omega, hbc, hcd, ?_, ?_, ?_⟩
    · nlinarith
    · push_cast; nlinarith
    · linear_combination heq

/-- Unit 122: PutnamBench.putnam_1978_b4 (Putnam 1978 B4). Prove exactly this statement; do not change it. -/
theorem proof :
  ∀ N : ℝ,
    ∃ a b c d : ℤ,
      a > N ∧ b > N ∧ c > N ∧ d > N ∧
      a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = a * b * c + a * b * d + a * c * d + b * c * d := by
  intro N
  obtain ⟨k, hk⟩ := exists_nat_gt N
  have h1 := step4_prop k
  have h2 := step4_prop (k + 3)
  rcases h_eq1 : step4^[k] (1, 1, 1, 1) with ⟨a0, b0, c0, d0⟩
  rw [h_eq1] at h1
  have h_shift : step4^[k + 3] (1, 1, 1, 1) =
      step4 (step4 (step4 (a0, b0, c0, d0))) := by
    rw [← h_eq1]
    simp only [Function.iterate_succ_apply']
  rw [h_shift] at h2
  dsimp only [step4] at h2
  rcases h2 with ⟨ha, hab, hbc, hcd, hd, heq⟩
  set A := d0
  set B := b0 * c0 + b0 * d0 + c0 * d0 - a0
  set C := c0 * d0 + c0 * B + d0 * B - b0
  set D := d0 * B + d0 * C + B * C - c0
  have hA_gt : (A : ℝ) > N := by
    have hk1 : (k : ℤ) + 1 ≤ A := h1.2.2.2.2.1
    have hk_real : ((k : ℤ) : ℝ) > N := by exact_mod_cast hk
    have hA_real : ((k : ℤ) : ℝ) + 1 ≤ (A : ℝ) := by exact_mod_cast hk1
    linarith
  have hAB : (A : ℝ) ≤ (B : ℝ) := by exact_mod_cast hab
  have hBC : (B : ℝ) ≤ (C : ℝ) := by exact_mod_cast hbc
  have hCD : (C : ℝ) ≤ (D : ℝ) := by exact_mod_cast hcd
  exact ⟨A, B, C, D, hA_gt, by linarith, by linarith, by linarith, heq⟩

end Thsis.Unit122
