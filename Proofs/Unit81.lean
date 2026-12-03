import Statements.PutnamBench.Putnam1971A4

open Set MvPolynomial
open PutnamBench

namespace Thsis.Unit81

/-- Unit 81: PutnamBench.putnam_1971_a4 (Putnam 1971 A4). Prove exactly this statement; do not change it. -/
theorem proof (ε : ℝ)
(hε : 0 < ε ∧ ε < 1)
(P : ℕ → ℝ → MvPolynomial (Fin 2) ℝ)
(hP : P = fun (n : ℕ) (δ : ℝ) => (MvPolynomial.X 0 + MvPolynomial.X 1)^n * ((MvPolynomial.X 0)^2 - (MvPolynomial.C (2 - δ))*(MvPolynomial.X 0)*(MvPolynomial.X 1) + (MvPolynomial.X 1)^2))
: ∃ N : ℕ, ∀ n ≥ N, ∀ i : Fin 2 →₀ ℕ, MvPolynomial.coeff i (P n ε) ≥ 0 := by
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (4 / ε)
  refine ⟨max N₀ 2, fun n hn i => ?_⟩
  have hn2 : 2 ≤ n := le_trans (le_max_right N₀ 2) hn
  have hnN0 : N₀ ≤ n := le_trans (le_max_left N₀ 2) hn
  have hεn : 4 ≤ ε * (n : ℝ) := by
    have h1 : 4 / ε < (n : ℝ) := lt_of_lt_of_le hN₀ (Nat.cast_le.mpr hnN0)
    have h2 : 4 < ε * (n : ℝ) := (div_lt_iff₀ hε.1).mp h1 |>.trans_eq (mul_comm _ _)
    exact h2.le
  rw [hP]
  dsimp only
  have hQ : (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) ^ 2 -
      MvPolynomial.C (2 - ε) * MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 1 ^ 2 =
      MvPolynomial.monomial (Finsupp.single 0 2) 1 -
      MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 1) (2 - ε) +
      MvPolynomial.monomial (Finsupp.single 1 2) 1 := by
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial]
    simp only [MvPolynomial.X, MvPolynomial.monomial_mul, MvPolynomial.C_mul_monomial, mul_one]
  rw [hQ, mul_add, mul_sub]
  simp only [MvPolynomial.coeff_add, MvPolynomial.coeff_sub, MvPolynomial.coeff_mul_monomial',
    mul_one]
  let p := i 0
  let q := i 1
  have h_le02 : Finsupp.single (0 : Fin 2) 2 ≤ i ↔ 2 ≤ p := by
    rw [Finsupp.le_iff]
    constructor
    · intro h; simpa using h 0 (by simp)
    · intro hp j _
      fin_cases j
      · simpa using hp
      · simp
  have h_le12 : Finsupp.single (1 : Fin 2) 2 ≤ i ↔ 2 ≤ q := by
    rw [Finsupp.le_iff]
    constructor
    · intro h; simpa using h 1 (by simp)
    · intro hq j _
      fin_cases j
      · simp
      · simpa using hq
  have h_le11 : Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1 ≤ i ↔ 1 ≤ p ∧ 1 ≤ q := by
    rw [Finsupp.le_iff]
    constructor
    · intro h
      exact ⟨by simpa using h 0 (by simp), by simpa using h 1 (by simp)⟩
    · rintro ⟨hp, hq⟩ j _
      fin_cases j
      · simpa using hp
      · simpa using hq
  simp only [h_le02, h_le12, h_le11, MvPolynomial.coeff_add_pow, Finsupp.tsub_apply,
    Finsupp.single_apply, Finsupp.add_apply]
  simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, add_zero, zero_add,
    Finset.HasAntidiagonal.mem_antidiagonal]
  change (if 2 ≤ p then ↑(if p - 2 + q = n then n.choose (p - 2) else 0) else 0) -
      (if 1 ≤ p ∧ 1 ≤ q then ↑(if p - 1 + (q - 1) = n then n.choose (p - 1) else 0) * (2 - ε) else 0) +
      (if 2 ≤ q then ↑(if p + (q - 2) = n then n.choose p else 0) else 0) ≥ 0
  by_cases hpq : p + q = n + 2
  · have ht1 : (if 2 ≤ p then (↑(if p - 2 + q = n then n.choose (p - 2) else 0) : ℝ) else 0) =
        if 2 ≤ p then ↑(n.choose (p - 2)) else 0 := by
      split_ifs with h1 h2 <;> first | rfl | omega
    have ht2 : (if 1 ≤ p ∧ 1 ≤ q then (↑(if p - 1 + (q - 1) = n then n.choose (p - 1) else 0) : ℝ) * (2 - ε) else 0) =
        if 1 ≤ p ∧ 1 ≤ q then ↑(n.choose (p - 1)) * (2 - ε) else 0 := by
      split_ifs with h1 h2 <;> first | rfl | omega
    have ht3 : (if 2 ≤ q then (↑(if p + (q - 2) = n then n.choose p else 0) : ℝ) else 0) =
        if 2 ≤ q then ↑(n.choose p) else 0 := by
      split_ifs with h1 h2 <;> first | rfl | omega
    rw [ht1, ht2, ht3]
    rcases Nat.lt_trichotomy p 1 with hp0 | hp1 | hp2
    · have hp_eq : p = 0 := by omega
      have hq_ge : 2 ≤ q := by omega
      rw [if_neg (by omega), if_neg (by omega), if_pos hq_ge, hp_eq, Nat.choose_zero_right]
      norm_num
    · have hq_ge : 2 ≤ q := by omega
      rw [if_neg (by omega), if_pos ⟨by omega, by omega⟩, if_pos hq_ge, hp1,
        show 1 - 1 = 0 by rfl, Nat.choose_zero_right, Nat.choose_one_right]
      push_cast
      linarith [show (2 : ℝ) ≤ n from Nat.cast_le.mpr hn2, hε.1]
    · rcases Nat.lt_trichotomy q 1 with hq0 | hq1 | hq2
      · have hq_eq : q = 0 := by omega
        have hp_ge : 2 ≤ p := by omega
        have hp_eq : p - 2 = n := by omega
        rw [if_pos hp_ge, if_neg (by omega), if_neg (by omega), hp_eq, Nat.choose_self]
        norm_num
      · have hp_ge : 2 ≤ p := by omega
        have hp_eq : p - 2 = n - 1 := by omega
        have hp1_eq : p - 1 = n := by omega
        rw [if_pos hp_ge, if_pos ⟨by omega, by omega⟩, if_neg (by omega), hp_eq, hp1_eq,
          Nat.choose_self]
        have hch : n.choose (n - 1) = n := by
          rw [← Nat.choose_symm (by omega : n - 1 ≤ n), show n - (n - 1) = 1 by omega, Nat.choose_one_right]
        rw [hch]
        push_cast
        linarith [show (2 : ℝ) ≤ n from Nat.cast_le.mpr hn2, hε.1]
      · have hp_ge : 2 ≤ p := by omega
        have hq_ge : 2 ≤ q := by omega
        rw [if_pos hp_ge, if_pos ⟨by omega, by omega⟩, if_pos hq_ge]
        set k := p - 2
        have hp_eq : p = k + 2 := by omega
        have hk_le : k + 2 ≤ n := by omega
        rw [hp_eq]
        simp only [show k + 2 - 1 = k + 1 by omega]
        let a : ℕ := k + 1
        let b : ℕ := n - k - 1
        have hab : a + b = n := by omega
        have h_ch1 : (b + 1 : ℝ) * (n.choose k : ℝ) = (a : ℝ) * (n.choose (k + 1) : ℝ) := by
          have hnat : n.choose k * (n - k) = n.choose (k + 1) * (k + 1) := by
            have := Nat.choose_succ_right_eq n k
            linarith
          have hnat' : (b + 1) * n.choose k = a * n.choose (k + 1) := by
            have : n - k = b + 1 := by omega
            have : k + 1 = a := rfl
            nlinarith
          exact_mod_cast hnat'
        have h_ch2 : (a + 1 : ℝ) * (n.choose (k + 2) : ℝ) = (b : ℝ) * (n.choose (k + 1) : ℝ) := by
          have hnat : n.choose (k + 1) * (n - (k + 1)) = n.choose (k + 2) * (k + 2) := by
            have := Nat.choose_succ_right_eq n (k + 1)
            linarith
          have hnat' : (a + 1) * n.choose (k + 2) = b * n.choose (k + 1) := by
            have : n - (k + 1) = b := by omega
            have : k + 2 = a + 1 := by omega
            nlinarith
          exact_mod_cast hnat'
        have h_pos_ab : (0 : ℝ) < ((a : ℝ) + 1) * ((b : ℝ) + 1) := by positivity
        suffices h_mul : 0 ≤ 4 * (((a : ℝ) + 1) * ((b : ℝ) + 1)) *
            ((n.choose k : ℝ) - (n.choose (k + 1) : ℝ) * (2 - ε) + (n.choose (k + 2) : ℝ)) by
          by_contra hlt
          push Not at hlt
          have : 4 * (((a : ℝ) + 1) * ((b : ℝ) + 1)) *
              ((n.choose k : ℝ) - (n.choose (k + 1) : ℝ) * (2 - ε) + (n.choose (k + 2) : ℝ)) < 0 :=
            mul_neg_of_pos_of_neg (by positivity) hlt
          linarith
        have h_eq : 4 * (((a : ℝ) + 1) * ((b : ℝ) + 1)) *
            ((n.choose k : ℝ) - (n.choose (k + 1) : ℝ) * (2 - ε) + (n.choose (k + 2) : ℝ)) =
            (n.choose (k + 1) : ℝ) * ((4 - ε) * ((a : ℝ) - (b : ℝ)) ^ 2 +
              ((n : ℝ) + 2) * (ε * ((n : ℝ) + 2) - 4)) := by
          have hn_eq : (n : ℝ) = (a : ℝ) + (b : ℝ) := by exact_mod_cast hab.symm
          calc 4 * (((a : ℝ) + 1) * ((b : ℝ) + 1)) *
                ((n.choose k : ℝ) - (n.choose (k + 1) : ℝ) * (2 - ε) + (n.choose (k + 2) : ℝ))
              = 4 * ((a : ℝ) + 1) * (((b : ℝ) + 1) * (n.choose k : ℝ)) -
                  4 * (((a : ℝ) + 1) * ((b : ℝ) + 1)) * (n.choose (k + 1) : ℝ) * (2 - ε) +
                  4 * ((b : ℝ) + 1) * (((a : ℝ) + 1) * (n.choose (k + 2) : ℝ)) := by ring
            _ = 4 * ((a : ℝ) + 1) * ((a : ℝ) * (n.choose (k + 1) : ℝ)) -
                  4 * (((a : ℝ) + 1) * ((b : ℝ) + 1)) * (n.choose (k + 1) : ℝ) * (2 - ε) +
                  4 * ((b : ℝ) + 1) * ((b : ℝ) * (n.choose (k + 1) : ℝ)) := by
                  rw [h_ch1, h_ch2]
            _ = (n.choose (k + 1) : ℝ) * ((4 - ε) * ((a : ℝ) - (b : ℝ)) ^ 2 +
                  ((n : ℝ) + 2) * (ε * ((n : ℝ) + 2) - 4)) := by
                  rw [hn_eq]; ring
        rw [h_eq]
        refine mul_nonneg (Nat.cast_nonneg _) (add_nonneg ?_ ?_)
        · exact mul_nonneg (by linarith [hε.2]) (sq_nonneg _)
        · exact mul_nonneg (by positivity) (by linarith [hεn, hε.1])
  · have ht1 : (if 2 ≤ p then (↑(if p - 2 + q = n then n.choose (p - 2) else 0) : ℝ) else 0) = 0 := by
      split_ifs with h1 h2
      · exfalso; dsimp only [p, q] at h1 h2 hpq; omega
      · simp
      · rfl
    have ht2 : (if 1 ≤ p ∧ 1 ≤ q then (↑(if p - 1 + (q - 1) = n then n.choose (p - 1) else 0) : ℝ) * (2 - ε) else 0) = 0 := by
      split_ifs with h1 h2
      · exfalso; dsimp only [p, q] at h1 h2 hpq; omega
      · simp
      · rfl
    have ht3 : (if 2 ≤ q then (↑(if p + (q - 2) = n then n.choose p else 0) : ℝ) else 0) = 0 := by
      split_ifs with h1 h2
      · exfalso; dsimp only [p, q] at h1 h2 hpq; omega
      · simp
      · rfl
    rw [ht1, ht2, ht3]
    norm_num

end Thsis.Unit81
