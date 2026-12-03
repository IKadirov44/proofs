import Statements.PutnamBench.Putnam1965A3

open EuclideanGeometry Topology Filter Complex
open PutnamBench

namespace Thsis.Unit26

/-- Unit 26: PutnamBench.putnam_1965_a3 (Putnam 1965 A3). Prove exactly this statement; do not change it. -/
theorem proof (a : ℕ → ℝ)
(α : ℂ)
: Tendsto (fun n : ℕ => (∑ k ∈ Finset.Icc 1 n, exp (I * a k))/n) atTop (𝓝 α) ↔
Tendsto (fun n : ℕ => (∑ k ∈ Finset.Icc 1 (n^2), exp (I * a k))/n^2) atTop (𝓝 α) := by
  let S : ℕ → ℂ := fun n => ∑ k ∈ Finset.Icc 1 n, exp (I * a k)
  change Tendsto (fun n : ℕ => S n / (n : ℂ)) atTop (𝓝 α) ↔
      Tendsto (fun n : ℕ => S (n ^ 2) / (n : ℂ) ^ 2) atTop (𝓝 α)
  constructor
  · intro h
    have hsq : Tendsto (fun n : ℕ => n ^ 2) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro b
      refine ⟨b, fun n hn => ?_⟩
      calc b ≤ n := hn
        _ ≤ n * n := Nat.le_mul_self n
        _ = n ^ 2 := (sq n).symm
    have hcomp := h.comp hsq
    simpa [Function.comp_def, Nat.cast_pow] using hcomp
  · intro h
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M₀, hM₀⟩ := (Metric.tendsto_atTop.mp h) (ε / 3) (by positivity)
    obtain ⟨M₁, hM₁⟩ := exists_nat_gt (6 / ε)
    obtain ⟨M₂, hM₂⟩ := exists_nat_gt (6 * ‖α‖ / ε)
    let M : ℕ := max (max M₀ 1) (max M₁ M₂)
    refine ⟨M ^ 2, fun n hn => ?_⟩
    let m : ℕ := Nat.sqrt n
    have hm_ge_M : M ≤ m := Nat.le_sqrt.mpr (by simpa [sq] using hn)
    have hm_ge_M₀ : M₀ ≤ m := (le_max_left _ _ |>.trans (le_max_left _ _)).trans hm_ge_M
    have hm_ge_1 : 1 ≤ m := (le_max_right _ _ |>.trans (le_max_left _ _)).trans hm_ge_M
    have hm_ge_M₁ : M₁ ≤ m := (le_max_left _ _ |>.trans (le_max_right _ _)).trans hm_ge_M
    have hm_ge_M₂ : M₂ ≤ m := (le_max_right _ _ |>.trans (le_max_right _ _)).trans hm_ge_M
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_ge_1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      have : 1 ≤ n := (Nat.one_le_pow 2 M (by omega) |>.trans hn)
      exact_mod_cast this
    have hm_sq_le : m ^ 2 ≤ n := Nat.sqrt_le' n
    have hn_lt_succ : n < (m + 1) ^ 2 := Nat.lt_succ_sqrt' n
    have hn_sub_le : n - m ^ 2 ≤ 2 * m := by
      have hsucc : (m + 1) ^ 2 = m ^ 2 + 2 * m + 1 := by ring
      omega
    have hsub : Finset.Icc 1 (m ^ 2) ⊆ Finset.Icc 1 n :=
      Finset.Icc_subset_Icc_right hm_sq_le
    have hdiff_sum : S n - S (m ^ 2) = ∑ k ∈ Finset.Icc 1 n \ Finset.Icc 1 (m ^ 2), exp (I * a k) := by
      dsimp [S]
      rw [← Finset.sum_sdiff hsub]
      ring
    have hdiff_card : (Finset.Icc 1 n \ Finset.Icc 1 (m ^ 2)).card = n - m ^ 2 := by
      rw [Finset.card_sdiff_of_subset hsub, Nat.card_Icc, Nat.card_Icc]
      omega
    have hdiff_norm : ‖S n - S (m ^ 2)‖ ≤ 2 * (m : ℝ) := by
      rw [hdiff_sum]
      calc ‖∑ k ∈ Finset.Icc 1 n \ Finset.Icc 1 (m ^ 2), exp (I * a k)‖
          ≤ ∑ _ ∈ Finset.Icc 1 n \ Finset.Icc 1 (m ^ 2), (1 : ℝ) := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
            rw [Complex.norm_exp]
            simp
        _ = ((Finset.Icc 1 n \ Finset.Icc 1 (m ^ 2)).card : ℝ) := by simp
        _ = ((n - m ^ 2 : ℕ) : ℝ) := by rw [hdiff_card]
        _ ≤ 2 * (m : ℝ) := by exact_mod_cast hn_sub_le
    have hterm1 : ‖(S n - S (m ^ 2)) / (n : ℂ)‖ < ε / 3 := by
      rw [norm_div, Complex.norm_natCast]
      have hm_sq_real : (m : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast hm_sq_le
      have h1 : ‖S n - S (m ^ 2)‖ / (n : ℝ) ≤ 2 * (m : ℝ) / (m : ℝ) ^ 2 := by
        calc ‖S n - S (m ^ 2)‖ / (n : ℝ)
            ≤ (2 * (m : ℝ)) / (n : ℝ) := div_le_div_of_nonneg_right hdiff_norm hn_pos.le
          _ ≤ (2 * (m : ℝ)) / (m : ℝ) ^ 2 :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hm_sq_real
      have h2 : 2 * (m : ℝ) / (m : ℝ) ^ 2 = 2 / (m : ℝ) := by
        field_simp
      have h3 : (6 / ε) < (m : ℝ) := hM₁.trans_le (by exact_mod_cast hm_ge_M₁)
      have h4 : 2 / (m : ℝ) < ε / 3 := by
        rw [div_lt_iff₀ hm_pos]
        have hmε : 6 < (m : ℝ) * ε := (div_lt_iff₀ hε).mp h3
        linarith
      linarith
    have hm_ne_c : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn_ne_c : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by
      have : 1 ≤ n := (Nat.one_le_pow 2 M (by omega) |>.trans hn)
      omega)
    have hdecomp : S n / (n : ℂ) - α =
        (S n - S (m ^ 2)) / (n : ℂ) +
        ((m : ℂ) ^ 2 / (n : ℂ)) * (S (m ^ 2) / (m : ℂ) ^ 2 - α) +
        ((m : ℂ) ^ 2 / (n : ℂ) - 1) * α := by
      field_simp
      ring
    have hterm2 : ‖((m : ℂ) ^ 2 / (n : ℂ)) * (S (m ^ 2) / (m : ℂ) ^ 2 - α)‖ < ε / 3 := by
      rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast, Complex.norm_natCast]
      have hm_sq_real : (m : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast hm_sq_le
      have hratio : (m : ℝ) ^ 2 / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr hm_sq_real
      have hdist : ‖S (m ^ 2) / (m : ℂ) ^ 2 - α‖ < ε / 3 := by
        simpa [dist_eq_norm] using hM₀ m hm_ge_M₀
      calc (m : ℝ) ^ 2 / (n : ℝ) * ‖S (m ^ 2) / (m : ℂ) ^ 2 - α‖
          ≤ 1 * ‖S (m ^ 2) / (m : ℂ) ^ 2 - α‖ :=
            mul_le_mul_of_nonneg_right hratio (norm_nonneg _)
        _ < ε / 3 := by linarith
    have hterm3 : ‖((m : ℂ) ^ 2 / (n : ℂ) - 1) * α‖ < ε / 3 := by
      rw [norm_mul]
      have hsub_c : (m : ℂ) ^ 2 / (n : ℂ) - 1 = (((m : ℝ) ^ 2 / (n : ℝ) - 1 : ℝ) : ℂ) := by
        push_cast
        rfl
      rw [hsub_c, Complex.norm_real, Real.norm_eq_abs]
      have hm_sq_real : (m : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast hm_sq_le
      have hn_le_2m : (n : ℝ) - (m : ℝ) ^ 2 ≤ 2 * (m : ℝ) := by
        have : ((n - m ^ 2 : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hn_sub_le
        rwa [Nat.cast_sub hm_sq_le, Nat.cast_pow] at this
      have habs : |(m : ℝ) ^ 2 / (n : ℝ) - 1| ≤ 2 / (m : ℝ) := by
        have hnonpos : (m : ℝ) ^ 2 / (n : ℝ) - 1 ≤ 0 := by
          rw [sub_nonpos, div_le_one hn_pos]
          exact hm_sq_real
        rw [abs_of_nonpos hnonpos]
        have h1 : 1 - (m : ℝ) ^ 2 / (n : ℝ) = ((n : ℝ) - (m : ℝ) ^ 2) / (n : ℝ) := by
          field_simp
        rw [neg_sub, h1]
        calc ((n : ℝ) - (m : ℝ) ^ 2) / (n : ℝ)
            ≤ (2 * (m : ℝ)) / (n : ℝ) := div_le_div_of_nonneg_right hn_le_2m hn_pos.le
          _ ≤ (2 * (m : ℝ)) / (m : ℝ) ^ 2 :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hm_sq_real
          _ = 2 / (m : ℝ) := by field_simp
      have h3 : (6 * ‖α‖ / ε) < (m : ℝ) := hM₂.trans_le (by exact_mod_cast hm_ge_M₂)
      have h4 : (2 / (m : ℝ)) * ‖α‖ < ε / 3 := by
        have hmul : 6 * ‖α‖ < (m : ℝ) * ε := (div_lt_iff₀ hε).mp h3
        rw [div_mul_eq_mul_div, div_lt_iff₀ hm_pos]
        linarith
      calc |(m : ℝ) ^ 2 / (n : ℝ) - 1| * ‖α‖
          ≤ (2 / (m : ℝ)) * ‖α‖ := mul_le_mul_of_nonneg_right habs (norm_nonneg α)
        _ < ε / 3 := h4
    rw [dist_eq_norm, hdecomp]
    calc ‖(S n - S (m ^ 2)) / (n : ℂ) +
          ((m : ℂ) ^ 2 / (n : ℂ)) * (S (m ^ 2) / (m : ℂ) ^ 2 - α) +
          ((m : ℂ) ^ 2 / (n : ℂ) - 1) * α‖
        ≤ ‖(S n - S (m ^ 2)) / (n : ℂ) +
          ((m : ℂ) ^ 2 / (n : ℂ)) * (S (m ^ 2) / (m : ℂ) ^ 2 - α)‖ +
          ‖((m : ℂ) ^ 2 / (n : ℂ) - 1) * α‖ := norm_add_le _ _
      _ ≤ ‖(S n - S (m ^ 2)) / (n : ℂ)‖ +
          ‖((m : ℂ) ^ 2 / (n : ℂ)) * (S (m ^ 2) / (m : ℂ) ^ 2 - α)‖ +
          ‖((m : ℂ) ^ 2 / (n : ℂ) - 1) * α‖ := add_le_add (norm_add_le _ _) le_rfl
      _ < ε / 3 + ε / 3 + ε / 3 := by linarith
      _ = ε := by ring

end Thsis.Unit26
