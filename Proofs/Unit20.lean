import Statements.PutnamBench.Putnam1964B1

open Set Function Filter Topology
open PutnamBench

namespace Thsis.Unit20

/-- Unit 20: PutnamBench.putnam_1964_b1 (Putnam 1964 B1). Prove exactly this statement; do not change it. -/
theorem proof (a b : ℕ → ℕ)
    (h : ∀ n, 0 < a n)
    (h' : Summable fun n ↦ (1 : ℝ) / a n)
    (h'' : ∀ n, b n = {k | a k ≤ n}.ncard) :
    Tendsto (fun n ↦ (b n : ℝ) / n) atTop (𝓝 0) := by
  have hnonneg : ∀ k : ℕ, (0 : ℝ) ≤ (1 : ℝ) / a k := fun k => by positivity
  have hfin : ∀ n : ℕ, {k : ℕ | a k ≤ n}.Finite := by
    intro n
    have ht0 : Tendsto (fun k => (1 : ℝ) / a k) atTop (𝓝 0) := h'.tendsto_atTop_zero
    rw [Metric.tendsto_atTop] at ht0
    have hpos : (0 : ℝ) < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
    rcases ht0 _ hpos with ⟨K, hK⟩
    apply (Finset.finite_toSet (Finset.range K)).subset
    intro k hk
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra hge
    push Not at hge
    have hdist := hK k hge
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnonneg k)] at hdist
    have hak_le : (a k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk
    have hak_pos : (0 : ℝ) < (a k : ℝ) := by exact_mod_cast h k
    have hinv : (1 : ℝ) / ((n : ℝ) + 1) ≤ (1 : ℝ) / (a k : ℝ) :=
      one_div_le_one_div_of_le hak_pos (by linarith)
    linarith
  have hsum_nat := h'.hasSum.tendsto_sum_nat
  rw [Metric.tendsto_atTop] at hsum_nat ⊢
  intro ε hε
  rcases hsum_nat (ε / 2) (by linarith) with ⟨M, hM⟩
  have htail_M : (∑' k : ℕ, (1 : ℝ) / a k) - ∑ k ∈ Finset.range M, (1 : ℝ) / a k < ε / 2 := by
    have hdist := hM M le_rfl
    rw [Real.dist_eq] at hdist
    have hle : ∑ k ∈ Finset.range M, (1 : ℝ) / a k ≤ ∑' k : ℕ, (1 : ℝ) / a k :=
      h'.sum_le_tsum (Finset.range M) (fun k _ => hnonneg k)
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)] at hdist
    exact hdist
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((2 * (M : ℝ)) / ε)
  refine ⟨max N₀ 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hM_div : (M : ℝ) / (n : ℝ) < ε / 2 := by
    have hn_gt : (2 * (M : ℝ)) / ε < (n : ℝ) :=
      lt_of_lt_of_le hN₀ (by exact_mod_cast (le_trans (le_max_left _ _) hn))
    rw [div_lt_iff₀ hn_pos]
    have : 2 * (M : ℝ) < (n : ℝ) * ε := by
      rw [div_lt_iff₀ hε] at hn_gt
      linarith
    linarith
  let F : Finset ℕ := (hfin n).toFinset
  have hbn : b n = F.card := by
    rw [h'' n, Set.ncard_eq_toFinset_card _ (hfin n)]
  let F_low : Finset ℕ := F.filter (fun k => k < M)
  let F_high : Finset ℕ := F.filter (fun k => ¬ k < M)
  have hcard_split : F.card = F_low.card + F_high.card := by
    have hdisj : Disjoint F_low F_high := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      exact (Finset.mem_filter.mp hk2).2 (Finset.mem_filter.mp hk1).2
    have hunion : F_low ∪ F_high = F := by
      ext k
      simp only [Finset.mem_union, F_low, F_high, Finset.mem_filter]
      tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hlow_le : F_low.card ≤ M := by
    have hsub : F_low ⊆ Finset.range M := by
      intro k hk
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
    exact le_trans (Finset.card_le_card hsub) (by simp)
  have hhigh_sum : (F_high.card : ℝ) / (n : ℝ) ≤ ∑ k ∈ F_high, (1 : ℝ) / a k := by
    have h1 : (F_high.card : ℝ) / (n : ℝ) = ∑ _k ∈ F_high, ((1 : ℝ) / (n : ℝ)) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
    rw [h1]
    apply Finset.sum_le_sum
    intro k hk
    have hkF : k ∈ F := (Finset.mem_filter.mp hk).1
    have hka : a k ≤ n := (Set.Finite.mem_toFinset (hfin n)).mp hkF
    have hak_pos : (0 : ℝ) < (a k : ℝ) := by exact_mod_cast h k
    have hak_le : (a k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hka
    exact one_div_le_one_div_of_le hak_pos hak_le
  have hhigh_tail : ∑ k ∈ F_high, (1 : ℝ) / a k ≤ (∑' k : ℕ, (1 : ℝ) / a k) - ∑ k ∈ Finset.range M, (1 : ℝ) / a k := by
    have hdisj : Disjoint (Finset.range M) F_high := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      have hlt : k < M := Finset.mem_range.mp hk1
      exact (Finset.mem_filter.mp hk2).2 hlt
    have hunion : ∑ k ∈ Finset.range M ∪ F_high, (1 : ℝ) / a k ≤ ∑' k : ℕ, (1 : ℝ) / a k :=
      h'.sum_le_tsum _ (fun k _ => hnonneg k)
    rw [Finset.sum_union hdisj] at hunion
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  rw [hbn, hcard_split, Nat.cast_add, add_div]
  have hlow_div : (F_low.card : ℝ) / (n : ℝ) ≤ (M : ℝ) / (n : ℝ) := by
    apply div_le_div_of_nonneg_right _ (le_of_lt hn_pos)
    exact_mod_cast hlow_le
  linarith

end Thsis.Unit20

