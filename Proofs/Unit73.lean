import Statements.PutnamBench.Putnam1970A4

open Metric Set EuclideanGeometry Filter Topology
open PutnamBench

namespace Thsis.Unit73

/-- Unit 73: PutnamBench.putnam_1970_a4 (Putnam 1970 A4). Prove exactly this statement; do not change it. -/
theorem proof (x : ℕ → ℝ)
(hxlim : Tendsto (fun n => x (n+2) - x n) atTop (𝓝 0))
: Tendsto (fun n => (x (n+1) - x (n))/(n+1)) atTop (𝓝 0) := by
  let d : ℕ → ℝ := fun n => x (n + 1) - x n
  rw [Metric.tendsto_atTop] at hxlim ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hxlim (ε / 4) (by positivity)
  have hd_step : ∀ k ≥ N, |d (k + 2) - d k| ≤ ε / 2 := by
    intro k hk
    have h1 := hN k hk
    have h2 := hN (k + 1) (by omega)
    rw [Real.dist_eq, sub_zero] at h1 h2
    have heq : d (k + 2) - d k = (x (k + 1 + 2) - x (k + 1)) - (x (k + 2) - x k) := by
      dsimp [d]; ring
    rw [heq]
    have htri := abs_sub (x (k + 1 + 2) - x (k + 1)) (x (k + 2) - x k)
    linarith
  have hd_iter : ∀ (r : ℕ) (q : ℕ), |d (N + r + 2 * q) - d (N + r)| ≤ (q : ℝ) * (ε / 2) := by
    intro r q
    induction q with
    | zero =>
      simp
    | succ q ih =>
      have hstep := hd_step (N + r + 2 * q) (by omega)
      have hidx : N + r + 2 * (q + 1) = N + r + 2 * q + 2 := by omega
      rw [hidx]
      have htri : |d (N + r + 2 * q + 2) - d (N + r)| ≤
          |d (N + r + 2 * q + 2) - d (N + r + 2 * q)| + |d (N + r + 2 * q) - d (N + r)| :=
        abs_sub_le _ _ _
      push_cast
      linarith
  let C : ℝ := max |d N| |d (N + 1)|
  have hC_nonneg : 0 ≤ C := le_trans (abs_nonneg _) (le_max_left _ _)
  obtain ⟨K, hK⟩ := exists_nat_gt (2 * C / ε)
  refine ⟨max N K, fun n hn => ?_⟩
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hnK : K ≤ n := le_trans (le_max_right _ _) hn
  let q : ℕ := (n - N) / 2
  let r : ℕ := (n - N) % 2
  have hdecomp : n = N + r + 2 * q := by omega
  have hr_cases : r = 0 ∨ r = 1 := by omega
  have hdnr_le : |d (N + r)| ≤ C := by
    rcases hr_cases with hr0 | hr1
    · rw [hr0, add_zero]; exact le_max_left _ _
    · rw [hr1]; exact le_max_right _ _
  have hdn_le : |d n| ≤ C + (q : ℝ) * (ε / 2) := by
    rw [hdecomp]
    have h1 := hd_iter r q
    have htri : |d (N + r + 2 * q)| ≤ |d (N + r + 2 * q) - d (N + r)| + |d (N + r)| := by
      have := abs_add_le (d (N + r + 2 * q) - d (N + r)) (d (N + r))
      simpa using this
    linarith
  have hq_le : (q : ℝ) ≤ (n : ℝ) + 1 := by
    have : q ≤ n + 1 := by omega
    exact_mod_cast this
  have hC_div : C / ((n : ℝ) + 1) < ε / 2 := by
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [div_lt_iff₀ hn_pos]
    have h1 : 2 * C / ε < (n : ℝ) + 1 := by
      have : (K : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnK
      linarith
    rw [div_lt_iff₀ hε] at h1
    linarith
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
  change |d n| / ((n : ℝ) + 1) < ε
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [div_lt_iff₀ hn_pos]
  have hC_mul : C < (ε / 2) * ((n : ℝ) + 1) := by
    rwa [div_lt_iff₀ hn_pos] at hC_div
  nlinarith

end Thsis.Unit73
