import Statements.PutnamBench.Putnam1981B3

open Topology Filter Set Polynomial Function
open PutnamBench

namespace Thsis.Unit132

private def fseq : ℕ → ℕ
  | 0 => 3
  | n + 1 => (fseq n) ^ 2 - fseq n + 3

/-- Unit 132: PutnamBench.putnam_1981_b3 (Putnam 1981 B3). Prove exactly this statement; do not change it. -/
theorem proof (P : ℕ → Prop)
    (hP : ∀ n, P n ↔
      ∀ p : ℕ, (Nat.Prime p ∧ p ∣ n^2 + 3) →
        ∃ k : ℕ, (p : ℤ) ∣ (k : ℤ)^2 + 3 ∧ k^2 < n) :
    ∀ n : ℕ, ∃ m : ℕ, (m : ℤ) > n ∧ P m := by
  have hP3 : P 3 := by
    rw [hP]
    intro p ⟨hp, hdvd⟩
    have h12 : p ∣ 12 := by simpa using hdvd
    have hp_le : p ≤ 12 := Nat.le_of_dvd (by norm_num) h12
    interval_cases p
    all_goals try exact absurd hp (by decide)
    all_goals try exact absurd h12 (by decide)
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num⟩
  have h_step : ∀ a : ℕ, 3 ≤ a → P a → P (a ^ 2 - a + 3) := by
    intro a ha hPa
    rw [hP]
    intro p ⟨hp, hdvd⟩
    have ha_le : a ≤ a ^ 2 := by nlinarith
    have h_m_eq : ((a ^ 2 - a + 3 : ℕ) : ℤ) = (a : ℤ) ^ 2 - (a : ℤ) + 3 := by
      rw [Nat.cast_add, Nat.cast_sub ha_le, Nat.cast_pow]
      rfl
    have h_id : ((a ^ 2 - a + 3 : ℕ) : ℤ) ^ 2 + 3 =
        (((a - 1 : ℕ) : ℤ) ^ 2 + 3) * ((a : ℤ) ^ 2 + 3) := by
      have h_sub : ((a - 1 : ℕ) : ℤ) = (a : ℤ) - 1 := by omega
      rw [h_m_eq, h_sub]
      ring
    have hdvd_int : (p : ℤ) ∣ ((a ^ 2 - a + 3 : ℕ) : ℤ) ^ 2 + 3 := by
      exact_mod_cast hdvd
    rw [h_id] at hdvd_int
    have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    rcases hp_int.dvd_or_dvd hdvd_int with h_left | h_right
    · refine ⟨a - 1, h_left, ?_⟩
      zify [show 1 ≤ a by omega, ha_le]
      nlinarith
    · have hdvd_nat : p ∣ a ^ 2 + 3 := by exact_mod_cast h_right
      rw [hP] at hPa
      rcases hPa p ⟨hp, hdvd_nat⟩ with ⟨k, hk_dvd, hk_lt⟩
      refine ⟨k, hk_dvd, ?_⟩
      have ha_lt : a < a ^ 2 - a + 3 := by
        zify [ha_le]
        nlinarith
      exact lt_trans hk_lt ha_lt
  have h_seq : ∀ n : ℕ, 3 ≤ fseq n ∧ n + 3 ≤ fseq n ∧ P (fseq n) := by
    intro n
    induction n with
    | zero => exact ⟨le_rfl, le_rfl, hP3⟩
    | succ n ih =>
      rcases ih with ⟨h3, hn, hPn⟩
      have ha_le : fseq n ≤ (fseq n) ^ 2 := by nlinarith
      have h_gt : fseq n < (fseq n) ^ 2 - fseq n + 3 := by
        zify [ha_le]
        nlinarith
      have h_eq : fseq (n + 1) = (fseq n) ^ 2 - fseq n + 3 := rfl
      rw [h_eq]
      exact ⟨by omega, by omega, h_step (fseq n) h3 hPn⟩
  intro n
  rcases h_seq n with ⟨_, hn, hPn⟩
  exact ⟨fseq n, by exact_mod_cast (by omega : n < fseq n), hPn⟩

end Thsis.Unit132
