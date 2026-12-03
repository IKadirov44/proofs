import Statements.PutnamBench.Putnam1966A3

open Topology Filter
open PutnamBench

namespace Thsis.Unit35

/-- Unit 35: PutnamBench.putnam_1966_a3 (Putnam 1966 A3). Prove exactly this statement; do not change it. -/
theorem proof (x : ℕ → ℝ)
(hx1 : 0 < x 1 ∧ x 1 < 1)
(hxi : ∀ n ≥ 1, x (n + 1) = (x n) * (1 - (x n)))
: Tendsto (fun n : ℕ => n * (x n)) atTop (𝓝 1) := by
  have hx_bounds : ∀ n ≥ 1, 0 < x n ∧ x n < 1 := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact hx1
    | succ k hk ih =>
      rw [hxi k hk]
      refine ⟨mul_pos ih.1 (sub_pos.mpr ih.2), ?_⟩
      nlinarith [sq_nonneg (x k - 1 / 2)]
  let y : ℕ → ℝ := fun n => (x n)⁻¹
  have hy_diff : ∀ n ≥ 1, y (n + 1) - y n = 1 / (1 - x n) := by
    intro n hn
    have hxn_pos : 0 < x n := (hx_bounds n hn).1
    have h1mxn_pos : 0 < 1 - x n := sub_pos.mpr (hx_bounds n hn).2
    dsimp [y]
    rw [hxi n hn]
    field_simp [hxn_pos.ne', h1mxn_pos.ne']
    ring
  have hy_ge : ∀ n : ℕ, 1 ≤ n → y 1 + ((n : ℝ) - 1) ≤ y n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      have h1 : 1 ≤ y (k + 1) - y k := by
        rw [hy_diff k hk, one_le_div (sub_pos.mpr (hx_bounds k hk).2)]
        linarith [(hx_bounds k hk).1]
      push_cast
      linarith
  have hx_tendsto_zero : Tendsto x atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (ε⁻¹ + 1)
    refine ⟨max N 2, fun n hn => ?_⟩
    have hn1 : 1 ≤ n := by omega
    have hyn_pos : 0 < y n := inv_pos.mpr (hx_bounds n hn1).1
    have hy1_pos : 0 < y 1 := inv_pos.mpr hx1.1
    have hn_gt : (n : ℝ) - 1 > ε⁻¹ := by
      have : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_left N 2) hn
      linarith
    have hyn_gt : ε⁻¹ < y n := by linarith [hy_ge n hn1]
    have hxn_lt : x n < ε := by
      rw [show x n = (y n)⁻¹ by simp [y]]
      exact (inv_lt_comm₀ hε hyn_pos).mp hyn_gt
    rw [Real.dist_eq, sub_zero, abs_of_pos (hx_bounds n hn1).1]
    exact hxn_lt
  have hy_diff_tendsto : Tendsto (fun n => y (n + 1) - y n) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n => 1 / (1 - x n)) atTop (𝓝 (1 / (1 - 0))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.sub hx_tendsto_zero) (by norm_num)
    simp only [sub_zero, div_one] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (hy_diff n hn).symm
  have hy_div_tendsto : Tendsto (fun n : ℕ => y n / (n : ℝ)) atTop (𝓝 1) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    rw [Metric.tendsto_atTop] at hy_diff_tendsto
    obtain ⟨N₀, hN₀⟩ := hy_diff_tendsto (ε / 2) (by positivity)
    set N := max N₀ 1
    obtain ⟨M₀, hM₀⟩ := exists_nat_gt (|y N - (N : ℝ)| / (ε / 2))
    refine ⟨max (N + 1) M₀, fun n hn => ?_⟩
    have hNn : N ≤ n := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have h_tele : y n - y N - ((n : ℝ) - (N : ℝ)) =
        ∑ k ∈ Finset.Ico N n, (y (k + 1) - y k - 1) := by
      have h1 : ∑ k ∈ Finset.Ico N n, (y (k + 1) - y k) = y n - y N := by
        clear hn hn_pos
        induction n, hNn using Nat.le_induction with
        | base => simp
        | succ m hm ih => rw [Finset.sum_Ico_succ_top hm, ih]; ring
      have h2 : ((n : ℝ) - (N : ℝ)) = ∑ _k ∈ Finset.Ico N n, (1 : ℝ) := by
        simp [Finset.sum_const, Nat.cast_sub hNn]
      rw [← h1, h2, ← Finset.sum_sub_distrib]
    have h_abs_tele : |y n - y N - ((n : ℝ) - (N : ℝ))| ≤ ((n : ℝ) - (N : ℝ)) * (ε / 2) := by
      rw [h_tele]
      calc |∑ k ∈ Finset.Ico N n, (y (k + 1) - y k - 1)|
          ≤ ∑ k ∈ Finset.Ico N n, |y (k + 1) - y k - 1| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k ∈ Finset.Ico N n, (ε / 2) := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hkN : N₀ ≤ k := le_trans (le_max_left N₀ 1) (Finset.mem_Ico.mp hk).1
            exact (hN₀ k hkN).le
        _ = ((n : ℝ) - (N : ℝ)) * (ε / 2) := by
            simp [Finset.sum_const, nsmul_eq_mul, Nat.cast_sub hNn]
    have h_err1 : |y N - (N : ℝ)| / (n : ℝ) < ε / 2 := by
      have hM₀_le : (M₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_right (N + 1) M₀) hn
      have h1 : |y N - (N : ℝ)| / (ε / 2) < (n : ℝ) := lt_of_lt_of_le hM₀ hM₀_le
      rwa [div_lt_iff₀ (by positivity), ← div_lt_iff₀' hn_pos] at h1
    have h_err2 : ((n : ℝ) - (N : ℝ)) / (n : ℝ) * (ε / 2) ≤ ε / 2 := by
      have hle : ((n : ℝ) - (N : ℝ)) / (n : ℝ) ≤ 1 := by
        rw [div_le_one hn_pos]
        have : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
        linarith
      nlinarith
    rw [Real.dist_eq, show y n / (n : ℝ) - 1 =
        (y n - y N - ((n : ℝ) - (N : ℝ)) + (y N - (N : ℝ))) / (n : ℝ) by
          field_simp [hn_pos.ne']; ring]
    rw [abs_div, abs_of_pos hn_pos, div_lt_iff₀ hn_pos]
    have h_tri := abs_add_le (y n - y N - ((n : ℝ) - (N : ℝ))) (y N - (N : ℝ))
    have h_mul1 : |y N - (N : ℝ)| < (ε / 2) * (n : ℝ) := by
      rwa [div_lt_iff₀ hn_pos] at h_err1
    have h_mul2 : ((n : ℝ) - (N : ℝ)) * (ε / 2) ≤ (ε / 2) * (n : ℝ) := by
      have : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      nlinarith
    linarith
  have h_inv : Tendsto (fun n : ℕ => (y n / (n : ℝ))⁻¹) atTop (𝓝 (1⁻¹ : ℝ)) :=
    hy_div_tendsto.inv₀ one_ne_zero
  simp only [inv_one] at h_inv
  refine h_inv.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  simp [y]

end Thsis.Unit35

