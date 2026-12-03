import Statements.PutnamBench.Putnam1975B6

open Polynomial Real Complex Matrix Filter Topology Multiset
open PutnamBench

namespace Thsis.Unit108

/-- Unit 108: PutnamBench.putnam_1975_b6 (Putnam 1975 B6). Prove exactly this statement; do not change it. -/
theorem proof (s : ℕ → ℝ)
(hs : s = fun (n : ℕ) => ∑ i ∈ Finset.Icc 1 n, 1/(i : ℝ))
: (∀ n : ℕ, n > 1 → n * (n+1 : ℝ)^(1/(n : ℝ)) < n + s n) ∧ (∀ n : ℕ, n > 2 → ((n : ℝ) - 1)*((n : ℝ)^(-1/(n-1 : ℝ))) < n - s n) := by
  have h_am_gm : ∀ (S : Finset ℕ) (f : ℕ → ℝ), S.Nonempty →
      (∀ i ∈ S, 0 < f i) → (∃ i₀ ∈ S, ∃ j₀ ∈ S, f i₀ ≠ f j₀) →
      (∏ i ∈ S, f i) ^ (1 / (S.card : ℝ)) < (∑ i ∈ S, f i) / (S.card : ℝ) := by
    intro S f hS_ne hf_pos ⟨i₀, hi₀, j₀, hj₀, hne⟩
    let A : ℝ := (∑ i ∈ S, f i) / (S.card : ℝ)
    have hcard_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS_ne.card_pos
    have hsum_pos : 0 < ∑ i ∈ S, f i := Finset.sum_pos hf_pos hS_ne
    have hA_pos : 0 < A := div_pos hsum_pos hcard_pos
    have h_ex_ne : ∃ i₁ ∈ S, f i₁ ≠ A := by
      by_cases h1 : f i₀ = A
      · exact ⟨j₀, hj₀, fun h2 => hne (h1.trans h2.symm)⟩
      · exact ⟨i₀, hi₀, h1⟩
    obtain ⟨i₁, hi₁, hne_A⟩ := h_ex_ne
    have h_prod_lt : ∏ i ∈ S, (f i / A) < 1 := by
      have h_le : ∀ i ∈ S, f i / A ≤ Real.exp (f i / A - 1) := fun i _ => by
        linarith [Real.add_one_le_exp (f i / A - 1)]
      have h_lt1 : f i₁ / A < Real.exp (f i₁ / A - 1) := by
        have h_ne0 : f i₁ / A - 1 ≠ 0 := by
          intro h0
          apply hne_A
          have : f i₁ / A = 1 := by linarith
          exact (div_eq_one_iff_eq hA_pos.ne').mp this
        linarith [Real.add_one_lt_exp h_ne0]
      have h_prod_erase_pos : 0 < ∏ i ∈ S.erase i₁, (f i / A) :=
        Finset.prod_pos fun i hi => div_pos (hf_pos i (Finset.mem_of_mem_erase hi)) hA_pos
      have h_prod_erase_le : ∏ i ∈ S.erase i₁, (f i / A) ≤ ∏ i ∈ S.erase i₁, Real.exp (f i / A - 1) :=
        Finset.prod_le_prod (fun i hi => (div_pos (hf_pos i (Finset.mem_of_mem_erase hi)) hA_pos).le)
          (fun i hi => h_le i (Finset.mem_of_mem_erase hi))
      have h_mul_lt : (f i₁ / A) * ∏ i ∈ S.erase i₁, (f i / A) <
          Real.exp (f i₁ / A - 1) * ∏ i ∈ S.erase i₁, Real.exp (f i / A - 1) := by
        calc (f i₁ / A) * ∏ i ∈ S.erase i₁, (f i / A)
            < Real.exp (f i₁ / A - 1) * ∏ i ∈ S.erase i₁, (f i / A) :=
              mul_lt_mul_of_pos_right h_lt1 h_prod_erase_pos
          _ ≤ Real.exp (f i₁ / A - 1) * ∏ i ∈ S.erase i₁, Real.exp (f i / A - 1) :=
              mul_le_mul_of_nonneg_left h_prod_erase_le (Real.exp_pos _).le
      rw [Finset.mul_prod_erase S (fun i => f i / A) hi₁,
        Finset.mul_prod_erase S (fun i => Real.exp (f i / A - 1)) hi₁,
        ← Real.exp_sum] at h_mul_lt
      have h_sum_zero : ∑ i ∈ S, (f i / A - 1) = 0 := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const, nsmul_eq_mul, mul_one]
        dsimp [A]
        field_simp [hcard_pos.ne', hsum_pos.ne']
        ring
      rw [h_sum_zero, Real.exp_zero] at h_mul_lt
      exact h_mul_lt
    rw [Finset.prod_div_distrib, Finset.prod_const] at h_prod_lt
    have hA_pow_pos : 0 < A ^ S.card := pow_pos hA_pos _
    have h_lt_pow : ∏ i ∈ S, f i < A ^ S.card := (div_lt_one hA_pow_pos).mp h_prod_lt
    have h_rpow := Real.rpow_lt_rpow (Finset.prod_nonneg fun i hi => (hf_pos i hi).le)
      h_lt_pow (one_div_pos.mpr hcard_pos)
    rwa [← Real.rpow_natCast A S.card, ← Real.rpow_mul hA_pos.le,
      mul_one_div_cancel hcard_pos.ne', Real.rpow_one] at h_rpow
  constructor
  · intro n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    let S := Finset.Icc 1 n
    let f : ℕ → ℝ := fun i => ((i : ℝ) + 1) / (i : ℝ)
    have hS_ne : S.Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
    have hS_card : S.card = n := by simp [S, Nat.card_Icc]
    have hf_pos : ∀ i ∈ S, 0 < f i := fun i hi => by
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
      have : (0 : ℝ) < i := Nat.cast_pos.mpr (by omega)
      dsimp [f]; positivity
    have h_ne : ∃ i₀ ∈ S, ∃ j₀ ∈ S, f i₀ ≠ f j₀ := by
      refine ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩,
        2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      dsimp [f]; norm_num
    have h_am := h_am_gm S f hS_ne hf_pos h_ne
    have h_prod : ∏ i ∈ S, f i = (n : ℝ) + 1 := by
      have h_ind : ∀ m : ℕ, 1 ≤ m → ∏ i ∈ Finset.Icc 1 m, (((i : ℝ) + 1) / (i : ℝ)) = (m : ℝ) + 1 := by
        intro m hm
        induction m with
        | zero => omega
        | succ k ih =>
          by_cases hk0 : k = 0
          · subst hk0; simp
          · rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ k + 1), ih (by omega)]
            have hk_ne : ((k : ℝ) + 1) ≠ 0 := by positivity
            push_cast
            field_simp [hk_ne]
      exact h_ind n (by omega)
    have h_sum : ∑ i ∈ S, f i = (n : ℝ) + s n := by
      rw [hs]
      dsimp [S, f]
      have h_eq : ∀ i ∈ Finset.Icc 1 n, ((i : ℝ) + 1) / (i : ℝ) = 1 + 1 / (i : ℝ) := by
        intro i hi
        have hi0 : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hi).1; omega)
        field_simp [hi0]
      rw [Finset.sum_congr rfl h_eq, Finset.sum_add_distrib, Finset.sum_const,
        Nat.card_Icc, nsmul_eq_mul, mul_one]
      simp [Nat.add_sub_cancel]
    rw [hS_card, h_prod, h_sum] at h_am
    exact (lt_div_iff₀' hn_pos).mp h_am
  · intro n hn
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) < n := by exact_mod_cast hn
      linarith
    let S := Finset.Icc 2 n
    let f : ℕ → ℝ := fun i => ((i : ℝ) - 1) / (i : ℝ)
    have hS_ne : S.Nonempty := ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
    have hS_card : S.card = n - 1 := by simp [S, Nat.card_Icc]
    have hf_pos : ∀ i ∈ S, 0 < f i := fun i hi => by
      have hi2 : 2 ≤ i := (Finset.mem_Icc.mp hi).1
      have : (1 : ℝ) < i := by exact_mod_cast (by omega : 1 < i)
      dsimp [f]; exact div_pos (sub_pos.mpr this) (by linarith)
    have h_ne : ∃ i₀ ∈ S, ∃ j₀ ∈ S, f i₀ ≠ f j₀ := by
      refine ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩,
        3, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      dsimp [f]; norm_num
    have h_am := h_am_gm S f hS_ne hf_pos h_ne
    have h_prod : ∏ i ∈ S, f i = 1 / (n : ℝ) := by
      have h_ind : ∀ m : ℕ, 2 ≤ m → ∏ i ∈ Finset.Icc 2 m, (((i : ℝ) - 1) / (i : ℝ)) = 1 / (m : ℝ) := by
        intro m hm
        induction m with
        | zero => omega
        | succ k ih =>
          by_cases hk1 : k ≤ 1
          · have hk2 : k + 1 = 2 := by omega
            rw [hk2]
            norm_num
          · rw [Finset.prod_Icc_succ_top (by omega : 2 ≤ k + 1), ih (by omega)]
            have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
            push_cast
            field_simp [hk_ne, hk1_ne]
            ring
      exact h_ind n (by omega)
    have h_sum : ∑ i ∈ S, f i = (n : ℝ) - s n := by
      rw [hs]
      dsimp [S, f]
      have h_eq : ∀ i ∈ Finset.Icc 2 n, ((i : ℝ) - 1) / (i : ℝ) = 1 - 1 / (i : ℝ) := by
        intro i hi
        have hi0 : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hi).1; omega)
        field_simp [hi0]
      rw [Finset.sum_congr rfl h_eq, Finset.sum_sub_distrib, Finset.sum_const,
        Nat.card_Icc, nsmul_eq_mul, mul_one]
      have h_split : ∑ i ∈ Finset.Icc 1 n, (1 : ℝ) / (i : ℝ) =
          1 + ∑ i ∈ Finset.Icc 2 n, (1 : ℝ) / (i : ℝ) := by
        have h_ins : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [h_ins, Finset.sum_insert (by simp)]
        norm_num
      have h_card2 : ((n + 1 - 2 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        have : n + 1 - 2 = n - 1 := by omega
        rw [this, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      rw [h_card2, h_split]
      ring
    have h_card_r : (S.card : ℝ) = (n : ℝ) - 1 := by
      rw [hS_card, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    rw [h_card_r, h_prod, h_sum] at h_am
    have h_rpow_eq : (1 / (n : ℝ)) ^ (1 / ((n : ℝ) - 1)) = (n : ℝ) ^ (-1 / ((n : ℝ) - 1)) := by
      rw [one_div, Real.inv_rpow (Nat.cast_nonneg n), ← Real.rpow_neg (Nat.cast_nonneg n), neg_div]
    rw [h_rpow_eq] at h_am
    exact (lt_div_iff₀' hn1_pos).mp h_am

end Thsis.Unit108

