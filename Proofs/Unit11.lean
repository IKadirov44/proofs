import Statements.PutnamBench.Putnam1963A4

open Filter Set
open PutnamBench

namespace Thsis.Unit11

/-- Unit 11: PutnamBench.putnam_1963_a4 (Putnam 1963 A4). Prove exactly this statement; do not change it. -/
theorem proof (T : (ℕ → ℝ) → (ℕ → ℝ))
    (T_def : ∀ a n, T a n = n * ((1 + a (n + 1)) / a n - 1))
    (P : (ℕ → ℝ) → ℝ → Prop)
    (P_def : ∀ a C, P a C ↔ C ≤ limsup (T a) atTop ∨ ¬ BddAbove (range (T a))) :
    (∀ a, (∀ n, 0 < a n) → P a 1) ∧ (∀ C > 1, ∃ a, (∀ n, 0 < a n) ∧ ¬ P a C) := by
  constructor
  · intro a ha
    rw [P_def]
    by_contra h
    push Not at h
    rcases h with ⟨hlim, hbdd⟩
    set c : ℝ := (limsup (T a) atTop + 1) / 2
    have hlc : limsup (T a) atTop < c := by dsimp [c]; linarith
    have hc1 : c < 1 := by dsimp [c]; linarith
    have hbdd_under : IsBoundedUnder (· ≤ ·) atTop (T a) := by
      rcases hbdd with ⟨M, hM⟩
      exact ⟨M, Filter.eventually_map.mpr (Eventually.of_forall fun n => hM ⟨n, rfl⟩)⟩
    have hev : ∀ᶠ n in atTop, T a n < c :=
      eventually_lt_of_limsup_lt hlc hbdd_under
    rw [Filter.eventually_atTop] at hev
    rcases hev with ⟨N₀, hN₀⟩
    set N : ℕ := max N₀ 1
    have hN1 : 1 ≤ N := le_max_right _ _
    have hstep : ∀ n ≥ N, (1 : ℝ) / ((n : ℝ) + 1) ≤ a n / (n : ℝ) - a (n + 1) / ((n + 1 : ℕ) : ℝ) := by
      intro n hn
      have hn1 : 1 ≤ n := le_trans hN1 hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have han_pos : 0 < a n := ha n
      have hT : T a n < c := hN₀ n (le_trans (le_max_left _ _) hn)
      rw [T_def] at hT
      have h1 : (1 + a (n + 1)) / a n - 1 < c / (n : ℝ) := by
        rwa [lt_div_iff₀ hn_pos, mul_comm]
      have h2 : 1 + a (n + 1) < a n * (1 + c / (n : ℝ)) := by
        have h1' : (1 + a (n + 1)) / a n < 1 + c / (n : ℝ) := by linarith
        rwa [div_lt_iff₀ han_pos, mul_comm] at h1'
      have h3 : a n * (1 + c / (n : ℝ)) < a n * (((n : ℝ) + 1) / (n : ℝ)) := by
        apply mul_lt_mul_of_pos_left _ han_pos
        have : 1 + c / (n : ℝ) = ((n : ℝ) + c) / (n : ℝ) := by field_simp
        rw [this]
        exact div_lt_div_of_pos_right (by linarith) hn_pos
      have h4 : 1 + a (n + 1) < a n * (((n : ℝ) + 1) / (n : ℝ)) := lt_trans h2 h3
      have h5 : (1 + a (n + 1)) / ((n : ℝ) + 1) < a n / (n : ℝ) := by
        rw [div_lt_iff₀ hn1_pos]
        calc 1 + a (n + 1) < a n * (((n : ℝ) + 1) / (n : ℝ)) := h4
          _ = a n / (n : ℝ) * ((n : ℝ) + 1) := by ring
      have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      have hsplit : (1 + a (n + 1)) / ((n : ℝ) + 1) = 1 / ((n : ℝ) + 1) + a (n + 1) / ((n : ℝ) + 1) := by ring
      linarith
    have hsum_bound : ∀ M ≥ N, ∑ k ∈ Finset.Ico N M, (1 : ℝ) / ((k : ℝ) + 1) ≤ a N / (N : ℝ) := by
      intro M hM
      have hle : ∑ k ∈ Finset.Ico N M, (1 : ℝ) / ((k : ℝ) + 1) ≤
          ∑ k ∈ Finset.Ico N M, (a k / (k : ℝ) - a (k + 1) / ((k + 1 : ℕ) : ℝ)) := by
        apply Finset.sum_le_sum
        intro k hk
        exact hstep k (Finset.mem_Ico.mp hk).1
      have htele : ∑ k ∈ Finset.Ico N M, (a k / (k : ℝ) - a (k + 1) / ((k + 1 : ℕ) : ℝ)) =
          a N / (N : ℝ) - a M / (M : ℝ) := by
        clear hle
        induction M, hM using Nat.le_induction with
        | base => simp
        | succ m hm ih =>
          rw [Finset.sum_Ico_succ_top hm, ih]
          ring
      have haM_nonneg : 0 ≤ a M / (M : ℝ) := by
        apply div_nonneg (le_of_lt (ha M))
        exact_mod_cast Nat.zero_le M
      linarith
    have hdiv := Real.tendsto_sum_range_one_div_nat_succ_atTop
    rw [Filter.tendsto_atTop_atTop] at hdiv
    rcases hdiv (∑ k ∈ Finset.range N, (1 : ℝ) / ((k : ℝ) + 1) + a N / (N : ℝ) + 1) with ⟨M₀, hM₀⟩
    set M : ℕ := max M₀ N
    have hNM : N ≤ M := le_max_right _ _
    have hbig := hM₀ M (le_max_left _ _)
    have hsplit : ∑ k ∈ Finset.range M, (1 : ℝ) / ((k : ℝ) + 1) =
        ∑ k ∈ Finset.range N, (1 : ℝ) / ((k : ℝ) + 1) + ∑ k ∈ Finset.Ico N M, (1 : ℝ) / ((k : ℝ) + 1) := by
      rw [← Finset.sum_range_add_sum_Ico _ hNM]
    have hbd := hsum_bound M hNM
    linarith
  · intro C hC
    set c : ℝ := 2 / (C - 1)
    have hc_pos : 0 < c := by dsimp [c]; exact div_pos (by norm_num) (by linarith)
    refine ⟨fun n => c * ((n : ℝ) + 1), fun n => by positivity, ?_⟩
    rw [P_def]
    push Not
    have hT_eq : ∀ n : ℕ, T (fun k => c * ((k : ℝ) + 1)) n = ((n : ℝ) / ((n : ℝ) + 1)) * (1 + 1 / c) := by
      intro n
      rw [T_def]
      have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have h2 : c * ((n : ℝ) + 1) ≠ 0 := by positivity
      push_cast
      field_simp
      ring
    have hT_le : ∀ n : ℕ, T (fun k => c * ((k : ℝ) + 1)) n ≤ 1 + 1 / c := by
      intro n
      rw [hT_eq]
      have h1 : (n : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith
      have h2 : 0 ≤ 1 + 1 / c := by positivity
      nlinarith
    have hT_nonneg : ∀ n : ℕ, 0 ≤ T (fun k => c * ((k : ℝ) + 1)) n := by
      intro n
      rw [hT_eq]
      positivity
    constructor
    · have hcobdd : IsCoboundedUnder (· ≤ ·) atTop (T (fun k => c * ((k : ℝ) + 1))) :=
        isCoboundedUnder_le_of_le atTop hT_nonneg
      have hlim_le : limsup (T (fun k => c * ((k : ℝ) + 1))) atTop ≤ 1 + 1 / c :=
        limsup_le_of_le hcobdd (Eventually.of_forall hT_le)
      have h1c : 1 + 1 / c < C := by
        have : 1 / c = (C - 1) / 2 := by dsimp [c]; field_simp
        linarith
      linarith
    · exact ⟨1 + 1 / c, by rintro _ ⟨n, rfl⟩; exact hT_le n⟩

end Thsis.Unit11

