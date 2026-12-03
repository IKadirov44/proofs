import Statements.PutnamBench.Putnam1973A3

open Nat Set MeasureTheory Topology Filter
open PutnamBench

namespace Thsis.Unit96

/-- Unit 96: PutnamBench.putnam_1973_a3 (Putnam 1973 A3). Prove exactly this statement; do not change it. -/
theorem proof (b : ℤ → ℝ)
(hb : b = fun (n : ℤ) => sInf {k + (n : ℝ)/(k : ℝ) | k > (0 : ℤ)})
: ∀ n : ℤ, n > 0 → floor (b n) = floor (Real.sqrt (4 * n + 1)) := by
  intro n hn
  rw [hb]
  set m : ℕ := floor (Real.sqrt (4 * n + 1))
  have hm_ge : 2 ≤ m := by
    rw [Nat.le_floor_iff (Real.sqrt_nonneg _)]
    have h4 : (4 : ℝ) ≤ 4 * (n : ℝ) + 1 := by
      have : (1 : ℤ) ≤ n := hn
      exact_mod_cast (by omega : (4 : ℤ) ≤ 4 * n + 1)
    calc ((2 : ℕ) : ℝ) = Real.sqrt 4 := by norm_num
      _ ≤ Real.sqrt (4 * (n : ℝ) + 1) := Real.sqrt_le_sqrt h4
  have hm_sq_le : (m : ℤ) ^ 2 ≤ 4 * n + 1 := by
    have h1 : (m : ℝ) ≤ Real.sqrt (4 * (n : ℝ) + 1) := Nat.floor_le (Real.sqrt_nonneg _)
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hsq : (m : ℝ) ^ 2 ≤ 4 * (n : ℝ) + 1 := by
      nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 4 * (n : ℝ) + 1)]
    exact_mod_cast hsq
  have hlt_m1_sq : 4 * n + 1 < ((m : ℤ) + 1) ^ 2 := by
    have h1 : Real.sqrt (4 * (n : ℝ) + 1) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    have h0 : 0 ≤ Real.sqrt (4 * (n : ℝ) + 1) := Real.sqrt_nonneg _
    have hsq : 4 * (n : ℝ) + 1 < ((m : ℝ) + 1) ^ 2 := by
      nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 4 * (n : ℝ) + 1)]
    exact_mod_cast hsq
  have h_bdd : BddBelow {x : ℝ | ∃ k : ℤ, k > 0 ∧ (k : ℝ) + (n : ℝ) / (k : ℝ) = x} := by
    refine ⟨0, ?_⟩
    rintro x ⟨k, hk, rfl⟩
    have hk0 : (0 : ℝ) < k := Int.cast_pos.mpr hk
    have hn0 : (0 : ℝ) < n := Int.cast_pos.mpr hn
    positivity
  have h_ne : ({x : ℝ | ∃ k : ℤ, k > 0 ∧ (k : ℝ) + (n : ℝ) / (k : ℝ) = x}).Nonempty :=
    ⟨1 + (n : ℝ) / 1, 1, by norm_num, by norm_num⟩
  have h_lower : (m : ℝ) ≤ sInf {x : ℝ | ∃ k : ℤ, k > 0 ∧ (k : ℝ) + (n : ℝ) / (k : ℝ) = x} := by
    apply le_csInf h_ne
    rintro x ⟨k, hk, rfl⟩
    have hk0 : (0 : ℝ) < k := Int.cast_pos.mpr hk
    suffices h_int : (m : ℤ) * k ≤ k ^ 2 + n by
      have h_real : ((m : ℤ) : ℝ) * (k : ℝ) ≤ (k : ℝ) ^ 2 + (n : ℝ) := by exact_mod_cast h_int
      rw [← sub_nonneg]
      have : (k : ℝ) + (n : ℝ) / (k : ℝ) - (m : ℝ) = ((k : ℝ) ^ 2 + (n : ℝ) - (m : ℝ) * (k : ℝ)) / (k : ℝ) := by
        field_simp [hk0.ne']
      rw [this]
      exact div_nonneg (by push_cast at h_real; linarith) hk0.le
    rcases Nat.even_or_odd m with ⟨t, hm⟩ | ⟨t, hm⟩
    · have h4n : 4 * (t : ℤ) ^ 2 ≤ 4 * n := by
        have h_sq : 4 * (t : ℤ) ^ 2 ≤ 4 * n + 1 := by
          rw [hm] at hm_sq_le
          push_cast at hm_sq_le
          linarith
        omega
      rw [hm]
      push_cast
      nlinarith [sq_nonneg ((t : ℤ) - k)]
    · have h4n : 4 * (t : ℤ) ^ 2 + 4 * (t : ℤ) ≤ 4 * n := by
        have h_sq : (2 * (t : ℤ) + 1) ^ 2 ≤ 4 * n + 1 := by
          rw [hm] at hm_sq_le
          push_cast at hm_sq_le
          exact hm_sq_le
        linarith
      rw [hm]
      push_cast
      nlinarith [sq_nonneg (2 * (t : ℤ) + 1 - 2 * k)]
  have h_upper : sInf {x : ℝ | ∃ k : ℤ, k > 0 ∧ (k : ℝ) + (n : ℝ) / (k : ℝ) = x} < (m : ℝ) + 1 := by
    rcases Nat.even_or_odd m with ⟨t, hm⟩ | ⟨t, hm⟩
    · have ht : 0 < (t : ℤ) := by omega
      have hnt : n < (t : ℤ) * ((t : ℤ) + 1) := by
        rw [hm] at hlt_m1_sq
        push_cast at hlt_m1_sq
        linarith
      have h_mem : ((t : ℤ) : ℝ) + (n : ℝ) / ((t : ℤ) : ℝ) ∈
          {x : ℝ | ∃ k : ℤ, k > 0 ∧ (k : ℝ) + (n : ℝ) / (k : ℝ) = x} :=
        ⟨(t : ℤ), ht, rfl⟩
      have h_le := csInf_le h_bdd h_mem
      have ht0 : (0 : ℝ) < (t : ℤ) := Int.cast_pos.mpr ht
      have h_lt : ((t : ℤ) : ℝ) + (n : ℝ) / ((t : ℤ) : ℝ) < (m : ℝ) + 1 := by
        have hnt_r : (n : ℝ) < (t : ℝ) * ((t : ℝ) + 1) := by exact_mod_cast hnt
        rw [hm]
        push_cast
        rw [← sub_pos]
        have : (t : ℝ) + (t : ℝ) + 1 - ((t : ℝ) + (n : ℝ) / (t : ℝ)) =
            ((t : ℝ) * ((t : ℝ) + 1) - (n : ℝ)) / (t : ℝ) := by
          have ht0' : (t : ℝ) ≠ 0 := by exact_mod_cast ht0.ne'
          field_simp [ht0']
          ring
        rw [this]
        exact div_pos (by linarith) (by push_cast at ht0; exact ht0)
      linarith
    · have ht : 0 < (t : ℤ) + 1 := by omega
      have hnt : n < ((t : ℤ) + 1) ^ 2 := by
        rw [hm] at hlt_m1_sq
        push_cast at hlt_m1_sq
        linarith
      have h_mem : (((t : ℤ) + 1 : ℤ) : ℝ) + (n : ℝ) / (((t : ℤ) + 1 : ℤ) : ℝ) ∈
          {x : ℝ | ∃ k : ℤ, k > 0 ∧ (k : ℝ) + (n : ℝ) / (k : ℝ) = x} :=
        ⟨(t : ℤ) + 1, ht, rfl⟩
      have h_le := csInf_le h_bdd h_mem
      have ht0 : (0 : ℝ) < ((t : ℤ) + 1 : ℤ) := Int.cast_pos.mpr ht
      have h_lt : (((t : ℤ) + 1 : ℤ) : ℝ) + (n : ℝ) / (((t : ℤ) + 1 : ℤ) : ℝ) < (m : ℝ) + 1 := by
        have hnt_r : (n : ℝ) < ((t : ℝ) + 1) ^ 2 := by exact_mod_cast hnt
        rw [hm]
        push_cast
        rw [← sub_pos]
        have : (2 * (t : ℝ) + 1) + 1 - ((t : ℝ) + 1 + (n : ℝ) / ((t : ℝ) + 1)) =
            (((t : ℝ) + 1) ^ 2 - (n : ℝ)) / ((t : ℝ) + 1) := by
          have ht0' : (t : ℝ) + 1 ≠ 0 := by push_cast at ht0; exact ht0.ne'
          field_simp [ht0']
          ring
        rw [this]
        exact div_pos (by linarith) (by push_cast at ht0; exact ht0)
      linarith
  exact (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg m) h_lower)).mpr ⟨h_lower, h_upper⟩

end Thsis.Unit96

