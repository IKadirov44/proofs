import Statements.PutnamBench.Putnam1969B5

open Matrix Filter Topology Set Nat
open PutnamBench

namespace Thsis.Unit69

/-- Unit 69: PutnamBench.putnam_1969_b5 (Putnam 1969 B5). Prove exactly this statement; do not change it. -/
theorem proof (a : ℕ → ℝ)
(ha : StrictMono a ∧ (∀ x : ℕ, a x > 0))
(hinvasum : ∃ C : ℝ, Tendsto (fun n => ∑ i : Fin n, 1/(a i)) atTop (𝓝 C))
(k : ℝ → ℕ)
(hk : k = fun x => {n | a n ≤ x}.ncard)
: Tendsto (fun t => (k t)/t) atTop (𝓝 0) := by
  obtain ⟨ha_mono, ha_pos⟩ := ha
  obtain ⟨C, hC⟩ := hinvasum
  let S : ℕ → ℝ := fun n => ∑ i ∈ Finset.range n, 1 / a i
  have hS_eq : (fun n => ∑ i : Fin n, 1 / a i) = S := by
    ext n
    exact Fin.sum_univ_eq_sum_range (fun i => 1 / a i) n
  rw [hS_eq] at hC
  have hS_mono : Monotone S := by
    intro m n hmn
    dsimp [S]
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmn) ?_
    intro i _ _
    have := ha_pos i
    positivity
  have hS_le : ∀ n : ℕ, S n ≤ C := fun n => ge_of_tendsto hC (eventually_atTop.mpr ⟨n, fun m hm => hS_mono hm⟩)
  have hlt_imp_le : ∀ t : ℝ, 0 < t → ∀ i : ℕ, i < k t → a i ≤ t := by
    intro t _ht i hi
    by_contra hgt
    push Not at hgt
    have hsub : {n : ℕ | a n ≤ t} ⊆ Set.Iio i := by
      intro n hn
      change n < i
      by_contra hge
      push Not at hge
      have h1 : a i ≤ a n := ha_mono.monotone hge
      linarith [hn.out]
    have hcard : {n : ℕ | a n ≤ t}.ncard ≤ i := by
      have h1 : {n : ℕ | a n ≤ t}.ncard ≤ (Set.Iio i).ncard :=
        Set.ncard_le_ncard hsub (Set.finite_lt_nat i)
      have h2 : (Set.Iio i).ncard = i := by
        have hIio : Set.Iio i = (Finset.range i : Set ℕ) := by
          ext x
          simp
        rw [hIio, Set.ncard_coe_finset, Finset.card_range]
      omega
    rw [hk] at hi
    dsimp only at hi
    omega
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hC) (ε / 2) (by positivity)
  have hSN : C - S N < ε / 2 := by
    have h1 := hN N le_rfl
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hS_le N))] at h1
    exact h1
  let T : ℝ := max 1 (2 * (N : ℝ) / ε)
  refine ⟨T, fun t ht => ?_⟩
  have ht_pos : 0 < t := lt_of_lt_of_le (by norm_num) (le_trans (le_max_left _ _) ht)
  have ht_ge : 2 * (N : ℝ) / ε ≤ t := le_trans (le_max_right _ _) ht
  have hNt : (N : ℝ) / t ≤ ε / 2 := by
    rw [div_le_iff₀ ht_pos]
    rw [div_le_iff₀ hε] at ht_ge
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  by_cases hkN : k t ≤ N
  · have hkN' : (k t : ℝ) ≤ (N : ℝ) := by exact_mod_cast hkN
    have h1 : (k t : ℝ) / t ≤ (N : ℝ) / t := div_le_div_of_nonneg_right hkN' (le_of_lt ht_pos)
    linarith
  · push Not at hkN
    have hsum_Ico : ∑ i ∈ Finset.Ico N (k t), (1 / t) ≤ ∑ i ∈ Finset.Ico N (k t), (1 / a i) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hik : i < k t := (Finset.mem_Ico.mp hi).2
      have hait : a i ≤ t := hlt_imp_le t ht_pos i hik
      exact one_div_le_one_div_of_le (ha_pos i) hait
    have hsum_const : ∑ _i ∈ Finset.Ico N (k t), (1 / t) = ((k t : ℝ) - (N : ℝ)) / t := by
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub (le_of_lt hkN)]
      ring
    have hsum_diff : ∑ i ∈ Finset.Ico N (k t), (1 / a i) = S (k t) - S N := by
      dsimp [S]
      have h := Finset.sum_range_add_sum_Ico (fun i => 1 / a i) (le_of_lt hkN)
      linarith
    have htail : ((k t : ℝ) - (N : ℝ)) / t < ε / 2 := by
      have h1 : ((k t : ℝ) - (N : ℝ)) / t ≤ S (k t) - S N := by
        rw [← hsum_const, ← hsum_diff]
        exact hsum_Ico
      have h2 : S (k t) ≤ C := hS_le (k t)
      linarith
    have hsplit : (k t : ℝ) / t = ((k t : ℝ) - (N : ℝ)) / t + (N : ℝ) / t := by ring
    linarith

end Thsis.Unit69
