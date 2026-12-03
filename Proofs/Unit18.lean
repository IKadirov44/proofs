import Statements.PutnamBench.Putnam1964A5

open Set Function Filter Topology
open PutnamBench

namespace Thsis.Unit18

/-- Unit 18: PutnamBench.putnam_1964_a5 (Putnam 1964 A5). Prove exactly this statement; do not change it. -/
theorem proof (pa : (ℕ → ℝ) → Prop)
    (hpa : ∀ a, pa a ↔ (∀ n : ℕ, a n > 0) ∧ ∃ L : ℝ, Tendsto (fun N ↦ ∑ n ∈ Finset.range N, 1 / a n) atTop (𝓝 L)) :
    ∃ k : ℝ, ∀ a : ℕ → ℝ, pa a →
      ∑' n : ℕ, (n + 1) / (∑ i ∈ Finset.range (n + 1), a i) ≤ k * ∑' n : ℕ, 1 / a n := by
  refine ⟨3, fun a ha => ?_⟩
  rw [hpa] at ha
  rcases ha with ⟨ha_pos, L, hL⟩
  have ha_nonneg : ∀ n, 0 ≤ 1 / a n := fun n => by positivity [ha_pos n]
  have h_hasSum_a : HasSum (fun n => 1 / a n) L :=
    (hasSum_iff_tendsto_nat_of_nonneg ha_nonneg L).mpr hL
  have h_summable_a : Summable (fun n => 1 / a n) := h_hasSum_a.summable
  let f : ℕ → ℝ := fun n => ((n : ℝ) + 1) / (∑ i ∈ Finset.range (n + 1), a i)
  have hf_nonneg : ∀ n, 0 ≤ f n := fun n => by
    apply div_nonneg (by positivity)
    exact Finset.sum_nonneg (fun i _ => (ha_pos i).le)
  have h_bound : ∀ N, ∑ n ∈ Finset.range N, f n ≤ 3 * ∑' n : ℕ, 1 / a n := by
    intro N
    have h_step : ∀ n : ℕ, f n ≤
        (3 * (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) - 1 / (((n : ℝ) + 2) * ((n : ℝ) + 3)))) *
          ∑ i ∈ Finset.range (n + 1), ((i : ℝ) + 1) ^ 2 / a i := by
      intro n
      have h_tri : ∑ i ∈ Finset.range (n + 1), ((i : ℝ) + 1) =
          ((n : ℝ) + 1) * ((n : ℝ) + 2) / 2 := by
        induction n with
        | zero => norm_num
        | succ m ih =>
          rw [Finset.sum_range_succ, ih]
          push_cast
          ring
      have hA_pos : 0 < ∑ i ∈ Finset.range (n + 1), a i := by
        apply Finset.sum_pos (fun i _ => ha_pos i)
        exact ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩
      have h_cs : (∑ i ∈ Finset.range (n + 1), ((i : ℝ) + 1)) ^ 2 ≤
          (∑ i ∈ Finset.range (n + 1), a i) *
            (∑ i ∈ Finset.range (n + 1), ((i : ℝ) + 1) ^ 2 / a i) := by
        have h1 : ∑ i ∈ Finset.range (n + 1), ((i : ℝ) + 1) =
            ∑ i ∈ Finset.range (n + 1), Real.sqrt (a i) * (((i : ℝ) + 1) / Real.sqrt (a i)) := by
          apply Finset.sum_congr rfl
          intro i _
          have hsq : Real.sqrt (a i) ≠ 0 := (Real.sqrt_pos.mpr (ha_pos i)).ne'
          field_simp [hsq]
        have h2 : ∑ i ∈ Finset.range (n + 1), (Real.sqrt (a i)) ^ 2 =
            ∑ i ∈ Finset.range (n + 1), a i := by
          apply Finset.sum_congr rfl
          intro i _
          exact Real.sq_sqrt (ha_pos i).le
        have h3 : ∑ i ∈ Finset.range (n + 1), (((i : ℝ) + 1) / Real.sqrt (a i)) ^ 2 =
            ∑ i ∈ Finset.range (n + 1), ((i : ℝ) + 1) ^ 2 / a i := by
          apply Finset.sum_congr rfl
          intro i _
          rw [div_pow, Real.sq_sqrt (ha_pos i).le]
        rw [h1, ← h2, ← h3]
        exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      rw [h_tri] at h_cs
      have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hn3 : (0 : ℝ) < (n : ℝ) + 3 := by positivity
      have h_inv_le : f n ≤ (4 / (((n : ℝ) + 1) * ((n : ℝ) + 2) ^ 2)) *
          ∑ i ∈ Finset.range (n + 1), ((i : ℝ) + 1) ^ 2 / a i := by
        dsimp only [f]
        rw [div_le_iff₀ hA_pos]
        have h_coeff : (4 / (((n : ℝ) + 1) * ((n : ℝ) + 2) ^ 2)) *
            (((n : ℝ) + 1) * ((n : ℝ) + 2) ^ 2 / 4) = 1 := by
          field_simp [hn1.ne', hn2.ne']
        have h_mul := mul_le_mul_of_nonneg_left h_cs (by positivity : 0 ≤ 4 / (((n : ℝ) + 1) * ((n : ℝ) + 2) ^ 2))
        calc (n : ℝ) + 1
            = ((n : ℝ) + 1) * 1 := (mul_one _).symm
          _ = ((n : ℝ) + 1) * ((4 / (((n : ℝ) + 1) * ((n : ℝ) + 2) ^ 2)) *
                (((n : ℝ) + 1) * ((n : ℝ) + 2) ^ 2 / 4)) := by rw [h_coeff]
          _ = (4 / (((n : ℝ) + 1) * ((n : ℝ) + 2) ^ 2)) *
                ((((n : ℝ) + 1) * ((n : ℝ) + 2) / 2) ^ 2) := by ring
          _ ≤ (4 / (((n : ℝ) + 1) * ((n : ℝ) + 2) ^ 2)) *
                ((∑ i ∈ Finset.range (n + 1), a i) *
                  (∑ i ∈ Finset.range (n + 1), ((i : ℝ) + 1) ^ 2 / a i)) := h_mul
          _ = (4 / (((n : ℝ) + 1) * ((n : ℝ) + 2) ^ 2) *
                ∑ i ∈ Finset.range (n + 1), ((i : ℝ) + 1) ^ 2 / a i) *
                ∑ i ∈ Finset.range (n + 1), a i := by ring
      have h_frac : 4 / (((n : ℝ) + 1) * ((n : ℝ) + 2) ^ 2) ≤
          3 * (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) - 1 / (((n : ℝ) + 2) * ((n : ℝ) + 3))) := by
        rw [← sub_nonneg]
        have h_id : 3 * (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) -
            1 / (((n : ℝ) + 2) * ((n : ℝ) + 3))) -
            4 / (((n : ℝ) + 1) * ((n : ℝ) + 2) ^ 2) =
            2 * (n : ℝ) / (((n : ℝ) + 1) * ((n : ℝ) + 2) ^ 2 * ((n : ℝ) + 3)) := by
          field_simp [hn1.ne', hn2.ne', hn3.ne']
          ring
        rw [h_id]
        positivity
      have h_sum_nonneg : 0 ≤ ∑ i ∈ Finset.range (n + 1), ((i : ℝ) + 1) ^ 2 / a i :=
        Finset.sum_nonneg (fun i _ => div_nonneg (by positivity) (ha_pos i).le)
      exact h_inv_le.trans (mul_le_mul_of_nonneg_right h_frac h_sum_nonneg)
    have h_sum1 : ∑ n ∈ Finset.range N, f n ≤
        ∑ n ∈ Finset.range N, ∑ i ∈ Finset.range (n + 1),
          (3 * (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) - 1 / (((n : ℝ) + 2) * ((n : ℝ) + 3)))) *
            (((i : ℝ) + 1) ^ 2 / a i) := by
      apply Finset.sum_le_sum
      intro n _
      simpa [Finset.mul_sum] using h_step n
    have h_swap : (∑ n ∈ Finset.range N, ∑ i ∈ Finset.range (n + 1),
        (3 * (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) - 1 / (((n : ℝ) + 2) * ((n : ℝ) + 3)))) *
          (((i : ℝ) + 1) ^ 2 / a i)) =
        ∑ i ∈ Finset.range N, (3 * (((i : ℝ) + 1) ^ 2 / a i)) *
          ∑ n ∈ Finset.Ico i N,
            (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) - 1 / (((n : ℝ) + 2) * ((n : ℝ) + 3))) := by
      have h1 : ∀ n ∈ Finset.range N, ∑ i ∈ Finset.range (n + 1),
          (3 * (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) - 1 / (((n : ℝ) + 2) * ((n : ℝ) + 3)))) *
            (((i : ℝ) + 1) ^ 2 / a i) =
          ∑ i ∈ Finset.range N, if i ≤ n then
            (3 * (((i : ℝ) + 1) ^ 2 / a i)) *
              (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) - 1 / (((n : ℝ) + 2) * ((n : ℝ) + 3)))
          else 0 := by
        intro n hn
        rw [Finset.mem_range] at hn
        rw [← Finset.sum_filter]
        have hfilt : (Finset.range N).filter (fun i => i ≤ n) = Finset.range (n + 1) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_range]
          omega
        rw [hfilt]
        apply Finset.sum_congr rfl
        intro i _
        ring
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mem_range] at hi
      rw [← Finset.sum_filter, Finset.mul_sum]
      have hfilt : (Finset.range N).filter (fun n => i ≤ n) = Finset.Ico i N := by
        ext n
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
        omega
      rw [hfilt]
    have h_tele : ∀ i < N, ∑ n ∈ Finset.Ico i N,
        (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) - 1 / (((n : ℝ) + 2) * ((n : ℝ) + 3))) ≤
        1 / ((i : ℝ) + 1) ^ 2 := by
      intro i hi
      have h_eq : ∀ M, i < M → ∑ n ∈ Finset.Ico i M,
          (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) - 1 / (((n : ℝ) + 2) * ((n : ℝ) + 3))) =
          1 / (((i : ℝ) + 1) * ((i : ℝ) + 2)) - 1 / (((M : ℝ) + 1) * ((M : ℝ) + 2)) := by
        intro M
        induction M with
        | zero => intro h; omega
        | succ m ih =>
          intro h
          rcases Nat.lt_succ_iff_lt_or_eq.mp h with hi' | rfl
          · rw [Finset.sum_Ico_succ_top (by omega : i ≤ m), ih hi']
            push_cast
            ring
          · simp
            push_cast
            ring
      rw [h_eq N hi]
      have hi1 : (0 : ℝ) < (i : ℝ) + 1 := by positivity
      have hi2 : (0 : ℝ) < (i : ℝ) + 2 := by positivity
      have hN_nonneg : 0 ≤ 1 / (((N : ℝ) + 1) * ((N : ℝ) + 2)) := by positivity
      have h_le : 1 / (((i : ℝ) + 1) * ((i : ℝ) + 2)) ≤ 1 / ((i : ℝ) + 1) ^ 2 := by
        apply one_div_le_one_div_of_le (by positivity)
        nlinarith
      linarith
    have h_sum2 : (∑ i ∈ Finset.range N, (3 * (((i : ℝ) + 1) ^ 2 / a i)) *
        ∑ n ∈ Finset.Ico i N,
          (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) - 1 / (((n : ℝ) + 2) * ((n : ℝ) + 3)))) ≤
        3 * ∑ i ∈ Finset.range N, 1 / a i := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i hi
      rw [Finset.mem_range] at hi
      have h_coeff_nonneg : 0 ≤ 3 * (((i : ℝ) + 1) ^ 2 / a i) := by positivity [ha_pos i]
      have h1 := mul_le_mul_of_nonneg_left (h_tele i hi) h_coeff_nonneg
      have hi1 : (i : ℝ) + 1 ≠ 0 := by positivity
      have h2 : (3 * (((i : ℝ) + 1) ^ 2 / a i)) * (1 / ((i : ℝ) + 1) ^ 2) = 3 * (1 / a i) := by
        field_simp [hi1, (ha_pos i).ne']
      linarith
    have h_sum_le_tsum : ∑ i ∈ Finset.range N, 1 / a i ≤ ∑' i : ℕ, 1 / a i :=
      h_summable_a.sum_le_tsum (Finset.range N) (fun i _ => ha_nonneg i)
    linarith [h_sum1, h_swap, h_sum2, h_sum_le_tsum]
  have h_summable_f : Summable f := summable_of_sum_range_le hf_nonneg h_bound
  exact h_summable_f.tsum_le_of_sum_range_le h_bound

end Thsis.Unit18

