import Statements.PutnamBench.Putnam1969A6

open Matrix Filter Topology Set Nat
open PutnamBench

namespace Thsis.Unit65

/-- Unit 65: PutnamBench.putnam_1969_a6 (Putnam 1969 A6). Prove exactly this statement; do not change it. -/
theorem proof (x : ℕ → ℝ)
(y : ℕ → ℝ)
(hy1 : ∀ n ≥ 2, y n = x (n-1) + 2 * (x n))
(hy2 : ∃ c : ℝ, Tendsto y atTop (𝓝 c))
: ∃ C : ℝ, Tendsto x atTop (𝓝 C) := by
  obtain ⟨c, hc⟩ := hy2
  let C : ℝ := c / 3
  refine ⟨C, ?_⟩
  let z : ℕ → ℝ := fun n => x n - C
  let w : ℕ → ℝ := fun n => y n - c
  have hw0 : Tendsto w atTop (𝓝 0) := by
    simpa [w] using hc.sub_const c
  have hrec : ∀ n ≥ 2, z n = (w n - z (n - 1)) / 2 := by
    intro n hn
    have hyn := hy1 n hn
    dsimp [z, w, C]
    linarith
  rw [← tendsto_sub_nhds_zero_iff]
  change Tendsto z atTop (𝓝 0)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hw0 (ε / 2) (by positivity)
  let N := max N₀ 2
  have hbound : ∀ k : ℕ, |z (N + k)| ≤ (1 / 2 : ℝ) ^ k * |z N| + (ε / 2) * (1 - (1 / 2 : ℝ) ^ k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hge2 : N + (k + 1) ≥ 2 := by omega
      have hgeN0 : N + (k + 1) ≥ N₀ := by omega
      have hw_lt : |w (N + (k + 1))| < ε / 2 := by
        simpa [Real.dist_eq] using hN₀ (N + (k + 1)) hgeN0
      have hstep : z (N + (k + 1)) = (w (N + (k + 1)) - z (N + k)) / 2 := by
        simpa [Nat.add_sub_cancel] using hrec (N + (k + 1)) hge2
      rw [hstep, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have htri : |w (N + (k + 1)) - z (N + k)| ≤ |w (N + (k + 1))| + |z (N + k)| := abs_sub _ _
      have hpow : (1 / 2 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by ring
      rw [hpow]
      nlinarith
  have hhalf : Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k * |z N|) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_const |z N|
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hhalf (ε / 2) (by positivity)
  refine ⟨N + K, fun n hn => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (le_trans (Nat.le_add_right N K) hn)
  have hk_ge : k ≥ K := by omega
  have h1 := hbound k
  have h2 : (1 / 2 : ℝ) ^ k * |z N| < ε / 2 := by
    have := hK k hk_ge
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
    exact this
  have h3 : (1 / 2 : ℝ) ^ k ≥ 0 := by positivity
  rw [Real.dist_eq, sub_zero]
  nlinarith

end Thsis.Unit65
