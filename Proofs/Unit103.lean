import Statements.PutnamBench.Putnam1974B4

open Set Nat Polynomial Filter Topology
open PutnamBench

namespace Thsis.Unit103

/-- Unit 103: PutnamBench.putnam_1974_b4 (Putnam 1974 B4). Prove exactly this statement; do not change it. -/
theorem proof (f : ℝ × ℝ → ℝ)
(hfcontx : ∀ y : ℝ, Continuous (fun x => f ⟨x, y⟩))
(hfconty : ∀ x : ℝ, Continuous (fun y => f ⟨x, y⟩))
: ∃ g : ℕ → (ℝ × ℝ → ℝ), (∀ n : ℕ, Continuous (g n)) ∧ (∀ x y : ℝ, Tendsto (fun n => g n ⟨x, y⟩) atTop (𝓝 (f ⟨x, y⟩))) := by
  let w (n : ℕ) (x : ℝ) (k : ℤ) : ℝ := max 0 (1 - |((n : ℝ) + 1) * x - (k : ℝ)|)
  let g (n : ℕ) (p : ℝ × ℝ) : ℝ :=
    ∑ k ∈ Finset.Icc (-((n + 1 : ℤ) ^ 2)) ((n + 1 : ℤ) ^ 2),
      w n p.1 k * f ⟨(k : ℝ) / ((n : ℝ) + 1), p.2⟩
  refine ⟨g, ?_, ?_⟩
  · intro n
    apply continuous_finsetSum
    intro k _
    apply Continuous.mul
    · exact continuous_const.max (continuous_const.sub ((continuous_const.mul continuous_fst).sub continuous_const).abs)
    · exact (hfconty ((k : ℝ) / ((n : ℝ) + 1))).comp continuous_snd
  · intro x y
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.mp ((hfcontx y).continuousAt (x := x)) ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (max (|x| + 2) (1 / δ))
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq]
    set m : ℝ := (n : ℝ) + 1
    have hm_gt : |x| + 2 < m := by
      have h1 : |x| + 2 < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN
      have h2 : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
      linarith
    have hm_pos : 0 < m := by have := abs_nonneg x; linarith
    have hm_inv : 1 / m < δ := by
      have h1 : 1 / δ < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hN
      have h2 : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
      have h3 : 1 / δ < m := by linarith
      exact (div_lt_comm₀ hδ hm_pos).mp h3
    set M : ℤ := (n + 1 : ℤ) ^ 2
    set k₀ : ℤ := ⌊m * x⌋
    have hk₀_le : (k₀ : ℝ) ≤ m * x := Int.floor_le (m * x)
    have hk₀_gt : m * x < (k₀ : ℝ) + 1 := Int.lt_floor_add_one (m * x)
    have hm_bound : m * |x| + 1 ≤ m ^ 2 := by
      have hm2 : 2 ≤ m := by have := abs_nonneg x; linarith
      have hmul : m * |x| ≤ m * (m - 2) := mul_le_mul_of_nonneg_left (by linarith) hm_pos.le
      have hsq : m * (m - 2) + 1 ≤ m ^ 2 := by linarith [show m * (m - 2) + 1 = m ^ 2 - (2 * m - 1) by ring]
      linarith
    have hk₀_mem : k₀ ∈ Finset.Icc (-M) M := by
      rw [Finset.mem_Icc]
      have h_abs : |(k₀ : ℝ)| ≤ (M : ℝ) := by
        have h1 : -(m * |x| + 1) ≤ (k₀ : ℝ) := by
          have := neg_abs_le x
          nlinarith
        have h2 : (k₀ : ℝ) ≤ m * |x| + 1 := by
          have := le_abs_self x
          nlinarith
        rw [abs_le]
        have hM_cast : (M : ℝ) = m ^ 2 := by dsimp [M, m]; push_cast; ring
        rw [hM_cast]
        constructor <;> linarith
      exact_mod_cast abs_le.mp h_abs
    have hk₁_mem : k₀ + 1 ∈ Finset.Icc (-M) M := by
      rw [Finset.mem_Icc]
      have h_abs : |((k₀ + 1 : ℤ) : ℝ)| ≤ (M : ℝ) := by
        have h1 : -(m * |x| + 1) ≤ ((k₀ + 1 : ℤ) : ℝ) := by
          have := neg_abs_le x
          push_cast
          nlinarith
        have h2 : ((k₀ + 1 : ℤ) : ℝ) ≤ m * |x| + 1 := by
          have := le_abs_self x
          push_cast
          nlinarith
        rw [abs_le]
        have hM_cast : (M : ℝ) = m ^ 2 := by dsimp [M, m]; push_cast; ring
        rw [hM_cast]
        constructor <;> linarith
      exact_mod_cast abs_le.mp h_abs
    have hw_zero : ∀ k : ℤ, k ≠ k₀ → k ≠ k₀ + 1 → w n x k = 0 := by
      intro k hne0 hne1
      dsimp only [w]
      rw [max_eq_left_iff, sub_nonpos]
      rcases lt_or_gt_of_ne hne0 with hlt | hgt
      · have hk_le : k ≤ k₀ - 1 := by omega
        have hk_real : (k : ℝ) ≤ (k₀ : ℝ) - 1 := by exact_mod_cast hk_le
        have : 1 ≤ m * x - (k : ℝ) := by linarith
        exact this.trans (le_abs_self _)
      · have hk_ge : k₀ + 2 ≤ k := by omega
        have hk_real : (k₀ : ℝ) + 2 ≤ (k : ℝ) := by exact_mod_cast hk_ge
        have : 1 ≤ -(m * x - (k : ℝ)) := by linarith
        exact this.trans (neg_le_abs _)
    have hg_eq : g n ⟨x, y⟩ =
        w n x k₀ * f ⟨(k₀ : ℝ) / m, y⟩ + w n x (k₀ + 1) * f ⟨((k₀ + 1 : ℤ) : ℝ) / m, y⟩ := by
      dsimp only [g]
      have hne : k₀ ≠ k₀ + 1 := by omega
      rw [← Finset.add_sum_erase _ _ hk₀_mem]
      have hk₁_mem' : k₀ + 1 ∈ (Finset.Icc (-M) M).erase k₀ := Finset.mem_erase.mpr ⟨hne.symm, hk₁_mem⟩
      rw [← Finset.add_sum_erase _ _ hk₁_mem']
      have hrest : ∑ k ∈ ((Finset.Icc (-M) M).erase k₀).erase (k₀ + 1),
          w n x k * f ⟨(k : ℝ) / ((n : ℝ) + 1), y⟩ = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        rw [Finset.mem_erase, Finset.mem_erase] at hk
        rw [hw_zero k hk.2.1 hk.1, zero_mul]
      rw [hrest, add_zero]
    have hw0_eq : w n x k₀ = 1 - (m * x - k₀) := by
      dsimp only [w]
      rw [abs_of_nonneg (by linarith), max_eq_right (by linarith)]
    have hw1_eq : w n x (k₀ + 1) = m * x - k₀ := by
      dsimp only [w]
      push_cast
      rw [abs_of_nonpos (by linarith), max_eq_right (by linarith)]
      ring
    have hw_sum : w n x k₀ + w n x (k₀ + 1) = 1 := by linarith
    have hw0_nn : 0 ≤ w n x k₀ := le_max_left _ _
    have hw1_nn : 0 ≤ w n x (k₀ + 1) := le_max_left _ _
    have hf0 : |f ⟨(k₀ : ℝ) / m, y⟩ - f ⟨x, y⟩| < ε := by
      have hdist : dist ((k₀ : ℝ) / m) x < δ := by
        rw [Real.dist_eq, abs_of_nonpos (by rw [sub_nonpos, div_le_iff₀ hm_pos]; linarith)]
        have : -( (k₀ : ℝ) / m - x) = (m * x - k₀) / m := by field_simp [hm_pos.ne']; ring
        rw [this]
        have hlt : (m * x - k₀) / m < 1 / m := div_lt_div_of_pos_right (by linarith) hm_pos
        linarith
      simpa [Real.dist_eq] using hcont hdist
    have hf1 : |f ⟨((k₀ + 1 : ℤ) : ℝ) / m, y⟩ - f ⟨x, y⟩| < ε := by
      have hdist : dist (((k₀ + 1 : ℤ) : ℝ) / m) x < δ := by
        rw [Real.dist_eq, abs_of_pos (by rw [sub_pos, lt_div_iff₀ hm_pos]; push_cast; linarith)]
        have : ((k₀ + 1 : ℤ) : ℝ) / m - x = (1 - (m * x - k₀)) / m := by
          push_cast; field_simp [hm_pos.ne']; ring
        rw [this]
        have hle : (1 - (m * x - k₀)) / m ≤ 1 / m := div_le_div_of_nonneg_right (by linarith) hm_pos.le
        linarith
      simpa [Real.dist_eq] using hcont hdist
    have hdiff : g n ⟨x, y⟩ - f ⟨x, y⟩ =
        w n x k₀ * (f ⟨(k₀ : ℝ) / m, y⟩ - f ⟨x, y⟩) +
        w n x (k₀ + 1) * (f ⟨((k₀ + 1 : ℤ) : ℝ) / m, y⟩ - f ⟨x, y⟩) := by
      rw [hg_eq]
      calc w n x k₀ * f ⟨(k₀ : ℝ) / m, y⟩ + w n x (k₀ + 1) * f ⟨((k₀ + 1 : ℤ) : ℝ) / m, y⟩ - f ⟨x, y⟩
          = w n x k₀ * f ⟨(k₀ : ℝ) / m, y⟩ + w n x (k₀ + 1) * f ⟨((k₀ + 1 : ℤ) : ℝ) / m, y⟩ -
            (w n x k₀ + w n x (k₀ + 1)) * f ⟨x, y⟩ := by rw [hw_sum, one_mul]
        _ = _ := by ring
    rw [hdiff]
    calc |w n x k₀ * (f ⟨(k₀ : ℝ) / m, y⟩ - f ⟨x, y⟩) +
            w n x (k₀ + 1) * (f ⟨((k₀ + 1 : ℤ) : ℝ) / m, y⟩ - f ⟨x, y⟩)|
        ≤ |w n x k₀ * (f ⟨(k₀ : ℝ) / m, y⟩ - f ⟨x, y⟩)| +
          |w n x (k₀ + 1) * (f ⟨((k₀ + 1 : ℤ) : ℝ) / m, y⟩ - f ⟨x, y⟩)| := abs_add_le _ _
      _ = w n x k₀ * |f ⟨(k₀ : ℝ) / m, y⟩ - f ⟨x, y⟩| +
          w n x (k₀ + 1) * |f ⟨((k₀ + 1 : ℤ) : ℝ) / m, y⟩ - f ⟨x, y⟩| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hw0_nn, abs_of_nonneg hw1_nn]
      _ ≤ w n x k₀ * max |f ⟨(k₀ : ℝ) / m, y⟩ - f ⟨x, y⟩| |f ⟨((k₀ + 1 : ℤ) : ℝ) / m, y⟩ - f ⟨x, y⟩| +
          w n x (k₀ + 1) * max |f ⟨(k₀ : ℝ) / m, y⟩ - f ⟨x, y⟩| |f ⟨((k₀ + 1 : ℤ) : ℝ) / m, y⟩ - f ⟨x, y⟩| := by
          gcongr
          · exact le_max_left _ _
          · exact le_max_right _ _
      _ = max |f ⟨(k₀ : ℝ) / m, y⟩ - f ⟨x, y⟩| |f ⟨((k₀ + 1 : ℤ) : ℝ) / m, y⟩ - f ⟨x, y⟩| := by
          rw [← add_mul, hw_sum, one_mul]
      _ < ε := max_lt hf0 hf1

end Thsis.Unit103

