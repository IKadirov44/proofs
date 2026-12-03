import Statements.PutnamBench.Putnam1966A4

open Topology Filter
open PutnamBench

namespace Thsis.Unit36

private lemma round_sqrt_eq {n k : ℕ} (hk : 1 ≤ k)
    (hlo : k ^ 2 - k + 1 ≤ n) (hhi : n ≤ k ^ 2 + k) :
    round (Real.sqrt n) = (k : ℤ) := by
  have h1 : ((k : ℝ) - 1 / 2) ^ 2 < (n : ℝ) := by
    have hlo' : (k : ℝ) ^ 2 - (k : ℝ) + 1 ≤ (n : ℝ) := by
      have : k ^ 2 - k + 1 ≤ n := hlo
      have hkk : k ≤ k ^ 2 := Nat.le_self_pow (by omega) k
      have h1' : ((k ^ 2 - k + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
      rw [Nat.cast_add, Nat.cast_sub hkk, Nat.cast_pow, Nat.cast_one] at h1'
      exact h1'
    linarith
  have h2 : (n : ℝ) < ((k : ℝ) + 1 / 2) ^ 2 := by
    have hhi' : (n : ℝ) ≤ (k : ℝ) ^ 2 + (k : ℝ) := by exact_mod_cast hhi
    linarith
  have hsqrt_lo : (k : ℝ) - 1 / 2 < Real.sqrt n :=
    Real.lt_sqrt_of_sq_lt h1
  have hsqrt_hi : Real.sqrt n < (k : ℝ) + 1 / 2 :=
    (Real.sqrt_lt' (by positivity)).mpr h2
  have habs_x : |Real.sqrt n - (k : ℝ)| < 1 / 2 :=
    abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
  have habs_r : |Real.sqrt n - (round (Real.sqrt n) : ℝ)| ≤ 1 / 2 :=
    abs_sub_round (Real.sqrt n)
  have hdiff : |(round (Real.sqrt n) - (k : ℤ) : ℤ)| < (1 : ℝ) := by
    push_cast
    calc |(round (Real.sqrt n) : ℝ) - (k : ℝ)|
        = |((round (Real.sqrt n) : ℝ) - Real.sqrt n) + (Real.sqrt n - (k : ℝ))| := by
          ring_nf
      _ ≤ |(round (Real.sqrt n) : ℝ) - Real.sqrt n| + |Real.sqrt n - (k : ℝ)| := abs_add_le _ _
      _ = |Real.sqrt n - (round (Real.sqrt n) : ℝ)| + |Real.sqrt n - (k : ℝ)| := by
          rw [abs_sub_comm]
      _ < 1 / 2 + 1 / 2 := add_lt_add_of_le_of_lt habs_r habs_x
      _ = 1 := by norm_num
  have hdiff_int : |round (Real.sqrt n) - (k : ℤ)| < 1 := by exact_mod_cast hdiff
  rcases abs_lt.mp hdiff_int with ⟨_, _⟩
  omega

/-- Unit 36: PutnamBench.putnam_1966_a4 (Putnam 1966 A4). Prove exactly this statement; do not change it. -/
theorem proof (a : ℕ → ℤ)
(ha1 : a 1 = 2)
(hai : ∀ n ≥ 1, a (n + 1) = (if ∃ m : ℤ, m^2 = a n + 1 = True then a n + 2 else a n + 1))
: ∀ n ≥ 1, a n = n + round (Real.sqrt n) := by
  have hinv : ∀ n ≥ 1, ∃ k : ℕ, 1 ≤ k ∧ k ^ 2 - k + 1 ≤ n ∧ n ≤ k ^ 2 + k ∧ a n = (n : ℤ) + k := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      refine ⟨1, le_rfl, by norm_num, by norm_num, ?_⟩
      simp [ha1]
    | succ n hn ih =>
      rcases ih with ⟨k, hk1, hlo, hhi, ha_eq⟩
      have hstep := hai n hn
      by_cases hlast : n = k ^ 2 + k
      · have hsq : ∃ m : ℤ, m ^ 2 = a n + 1 := by
          refine ⟨(k : ℤ) + 1, ?_⟩
          rw [ha_eq, hlast]
          push_cast
          ring
        have hcond : ((∃ m : ℤ, m ^ 2 = a n + 1) = True) := eq_true hsq
        rw [if_pos hcond] at hstep
        refine ⟨k + 1, by omega, ?_, ?_, ?_⟩
        · have hkk1 : k + 1 ≤ (k + 1) ^ 2 := Nat.le_self_pow (by omega) (k + 1)
          zify [hkk1]
          rw [hlast]
          push_cast
          linarith
        · rw [hlast]
          nlinarith
        · rw [hstep, ha_eq]
          push_cast
          ring
      · have hnot_sq : ¬ ((∃ m : ℤ, m ^ 2 = a n + 1) = True) := by
          intro h
          obtain ⟨m, hm⟩ := of_eq_true h
          have hlt : n < k ^ 2 + k := lt_of_le_of_ne hhi hlast
          have hkk : k ≤ k ^ 2 := Nat.le_self_pow (by omega) k
          have hlo_z : ((k : ℤ) ^ 2 - k + 1) ≤ (n : ℤ) := by
            have : ((k ^ 2 - k + 1 : ℕ) : ℤ) ≤ (n : ℤ) := by exact_mod_cast hlo
            zify [hkk] at this
            exact this
          have hhi_z : (n : ℤ) < (k : ℤ) ^ 2 + k := by exact_mod_cast hlt
          have h_between1 : (k : ℤ) ^ 2 < m ^ 2 := by linarith
          have h_between2 : m ^ 2 < ((k : ℤ) + 1) ^ 2 := by linarith
          have hm_abs : (k : ℤ) < |m| ∧ |m| < (k : ℤ) + 1 := by
            constructor
            · nlinarith [abs_nonneg m, sq_abs m]
            · nlinarith [abs_nonneg m, sq_abs m]
          omega
        rw [if_neg hnot_sq] at hstep
        refine ⟨k, hk1, by omega, by omega, ?_⟩
        rw [hstep, ha_eq]
        push_cast
        ring
  intro n hn
  rcases hinv n hn with ⟨k, hk1, hlo, hhi, ha_eq⟩
  rw [ha_eq, round_sqrt_eq hk1 hlo hhi]

end Thsis.Unit36
