import Statements.PutnamBench.Putnam1966A6

open Topology Filter
open PutnamBench

namespace Thsis.Unit38

/-- Unit 38: PutnamBench.putnam_1966_a6 (Putnam 1966 A6). Prove exactly this statement; do not change it. -/
theorem proof (a : ℕ → (ℕ → ℝ))
(ha : ∀ n ≥ 1, a n n = n ∧ ∀ m ≥ 1, m < n → a n m = m * Real.sqrt (1 + a n (m + 1)))
: Tendsto (fun n => a n 1) atTop (𝓝 3) := by
  have ha_bounds : ∀ n ≥ 1, ∀ k, ∀ m ≥ 1, m + k = n → 0 ≤ a n m ∧ a n m ≤ (m : ℝ) * ((m : ℝ) + 2) := by
    intro n hn k
    induction k with
    | zero =>
      intro m hm hmk
      have hmn : m = n := by omega
      subst hmn
      rw [(ha m hn).1]
      refine ⟨Nat.cast_nonneg m, ?_⟩
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      nlinarith
    | succ k ih =>
      intro m hm hmk
      have hmn : m < n := by omega
      have h1 : m + 1 ≥ 1 := by omega
      have h2 : (m + 1) + k = n := by omega
      have ih' := ih (m + 1) h1 h2
      rw [(ha n hn).2 m hm hmn]
      refine ⟨mul_nonneg (Nat.cast_nonneg m) (Real.sqrt_nonneg _), ?_⟩
      have hsqrt : Real.sqrt (1 + a n (m + 1)) ≤ (m : ℝ) + 2 := by
        rw [Real.sqrt_le_iff]
        refine ⟨by positivity, ?_⟩
        have h_ih2 := ih'.2
        push_cast at h_ih2
        nlinarith
      exact mul_le_mul_of_nonneg_left hsqrt (Nat.cast_nonneg m)
  have ha_nonneg : ∀ n ≥ 1, ∀ m ≥ 1, m ≤ n → 0 ≤ a n m := fun n hn m hm hmn =>
    (ha_bounds n hn (n - m) m hm (Nat.add_sub_of_le hmn)).1
  have ha_le : ∀ n ≥ 1, ∀ m ≥ 1, m ≤ n → a n m ≤ (m : ℝ) * ((m : ℝ) + 2) := fun n hn m hm hmn =>
    (ha_bounds n hn (n - m) m hm (Nat.add_sub_of_le hmn)).2
  let r : ℕ → ℕ → ℝ := fun n m => a n m / ((m : ℝ) * ((m : ℝ) + 2))
  have hr_bounds : ∀ n ≥ 1, ∀ m ≥ 1, m ≤ n → 0 ≤ r n m ∧ r n m ≤ 1 := by
    intro n hn m hm hmn
    have hden : (0 : ℝ) < (m : ℝ) * ((m : ℝ) + 2) := by positivity
    refine ⟨div_nonneg (ha_nonneg n hn m hm hmn) hden.le, ?_⟩
    rw [div_le_one hden]
    exact ha_le n hn m hm hmn
  have hr_step : ∀ n ≥ 1, ∀ m ≥ 1, m < n → r n (m + 1) ≤ (r n m) ^ 2 := by
    intro n hn m hm hmn
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have hm2_pos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    have hr_le1 : r n (m + 1) ≤ 1 := (hr_bounds n hn (m + 1) (by omega) hmn).2
    have h_eq : a n (m + 1) = ((m : ℝ) + 1) * ((m : ℝ) + 3) * r n (m + 1) := by
      dsimp [r]
      have hden : ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) + 2) ≠ 0 := by positivity
      push_cast
      field_simp
      ring
    have h_rm_sq : (r n m) ^ 2 = (1 + a n (m + 1)) / ((m : ℝ) + 2) ^ 2 := by
      dsimp [r]
      rw [(ha n hn).2 m hm hmn]
      have h1a : 0 ≤ 1 + a n (m + 1) := by linarith [ha_nonneg n hn (m + 1) (by omega) hmn]
      rw [mul_div_mul_left _ _ hm_pos.ne', div_pow, Real.sq_sqrt h1a]
    rw [h_rm_sq, h_eq, le_div_iff₀ (sq_pos_of_pos hm2_pos)]
    have h_id : r n (m + 1) * ((m : ℝ) + 2) ^ 2 =
        r n (m + 1) + ((m : ℝ) + 1) * ((m : ℝ) + 3) * r n (m + 1) := by ring
    linarith
  have hr_pow : ∀ n : ℕ, 1 ≤ n → ∀ k, ∀ m ≥ 1, m + k = n →
      1 / ((n : ℝ) + 2) ≤ (r n m) ^ (2 ^ k) := by
    intro n hn k
    induction k with
    | zero =>
      intro m hm hmk
      have hmn : m = n := by omega
      subst hmn
      simp only [pow_zero, pow_one, r]
      rw [(ha m hn).1]
      have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
      field_simp [hm_pos.ne']
      rfl
    | succ k ih =>
      intro m hm hmk
      have hmn : m < n := by omega
      have ih' := ih (m + 1) (by omega) (by omega)
      have hstep := hr_step n hn m hm hmn
      have hpow_le : (r n (m + 1)) ^ (2 ^ k) ≤ ((r n m) ^ 2) ^ (2 ^ k) :=
        pow_le_pow_left₀ (hr_bounds n hn (m + 1) (by omega) hmn).1 hstep (2 ^ k)
      have hpow_eq : ((r n m) ^ 2) ^ (2 ^ k) = (r n m) ^ (2 ^ (k + 1)) := by
        rw [← pow_mul, pow_succ']
      linarith
  have h_2pow_ge : ∀ n ≥ 7, n * n ≤ 2 ^ (n - 1) := by
    intro n hn7
    induction n, hn7 using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      have h_eq : 2 ^ (k + 1 - 1) = 2 * 2 ^ (k - 1) := by
        rw [show k + 1 - 1 = (k - 1) + 1 by omega, pow_succ']
      rw [h_eq]
      nlinarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ := min (ε / 3) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ_lt1 : δ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * (1 - δ) / δ)
  refine ⟨max N₀ 7, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hn7 : 7 ≤ n := le_trans (le_max_right N₀ 7) hn
  have ha1_le3 : a n 1 ≤ 3 := by
    have := ha_le n hn1 1 (by omega) hn1
    norm_num at this
    exact this
  have h_pow_lb : 1 / ((n : ℝ) + 2) ≤ (a n 1 / 3) ^ (2 ^ (n - 1)) := by
    have h := hr_pow n hn1 (n - 1) 1 (by omega) (by omega)
    dsimp [r] at h
    norm_num at h ⊢
    exact h
  have ha1_gt : 3 - ε < a n 1 := by
    by_contra hle
    push Not at hle
    have h_ratio_le : a n 1 / 3 ≤ 1 - δ := by
      have : a n 1 / 3 ≤ 1 - ε / 3 := by linarith
      have : δ ≤ ε / 3 := min_le_left _ _
      linarith
    have h_ratio_nonneg : 0 ≤ a n 1 / 3 := by
      linarith [ha_nonneg n hn1 1 (by omega) hn1]
    have h_pow_ub : (a n 1 / 3) ^ (2 ^ (n - 1)) ≤ (1 - δ) ^ (2 ^ (n - 1)) :=
      pow_le_pow_left₀ h_ratio_nonneg h_ratio_le _
    have h_bern : 1 + (2 ^ (n - 1) : ℕ) * (δ / (1 - δ)) ≤ (1 - δ)⁻¹ ^ (2 ^ (n - 1)) := by
      have h1 : (1 - δ)⁻¹ = 1 + δ / (1 - δ) := by
        field_simp [(by linarith : 1 - δ ≠ 0)]
        ring
      rw [h1]
      exact one_add_mul_le_pow (by linarith [show (0 : ℝ) ≤ δ / (1 - δ) by positivity]) (2 ^ (n - 1))
    have h_inv_le : (1 - δ)⁻¹ ^ (2 ^ (n - 1)) ≤ (n : ℝ) + 2 := by
      rw [inv_pow]
      have hpos : 0 < (1 - δ) ^ (2 ^ (n - 1)) := pow_pos (by linarith) _
      rw [inv_le_comm₀ hpos (by positivity)]
      rw [one_div] at h_pow_lb
      linarith
    have h_2pow_r : ((n : ℝ) * (n : ℝ)) ≤ ((2 ^ (n - 1) : ℕ) : ℝ) := by
      exact_mod_cast h_2pow_ge n hn7
    have hn_gt : 2 * (1 - δ) / δ < (n : ℝ) := by
      have : (N₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_left N₀ 7) hn
      linarith
    have h_n_mul : 2 < (n : ℝ) * (δ / (1 - δ)) := by
      have h1 : 2 * (1 - δ) < (n : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hn_gt
      rw [← mul_div_assoc, lt_div_iff₀ (by linarith)]
      linarith
    have hn_ge7 : (7 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn7
    have h_mul : (n : ℝ) + 2 < ((n : ℝ) * (n : ℝ)) * (δ / (1 - δ)) := by
      nlinarith
    nlinarith [show (0 : ℝ) ≤ δ / (1 - δ) by positivity]
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ha1_le3)]
  linarith

end Thsis.Unit38

