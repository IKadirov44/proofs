import Statements.PutnamBench.Putnam1971B3

open Set MvPolynomial
open PutnamBench

namespace Thsis.Unit84

/-- Unit 84: PutnamBench.putnam_1971_b3 (Putnam 1971 B3). Prove exactly this statement; do not change it. -/
theorem proof (T : ℝ)
(hT : T > 0)
: MeasureTheory.volume {t : ℝ | t ≥ T ∧ Nat.floor t = 2 * (Nat.floor (t - T))} = 1 := by
  let k : ℕ := Nat.floor T
  have hk_le : (k : ℝ) ≤ T := Nat.floor_le hT.le
  have hk_lt : T < (k : ℝ) + 1 := Nat.lt_floor_add_one T
  let I1 : Set ℝ := Set.Ico (T + k) (2 * k + 1)
  let I2 : Set ℝ := Set.Ico (2 * k + 2) (T + k + 2)
  have h_set_eq : {t : ℝ | t ≥ T ∧ Nat.floor t = 2 * (Nat.floor (t - T))} = I1 ∪ I2 := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ico, I1, I2]
    constructor
    · rintro ⟨htT, hfl⟩
      set n : ℕ := Nat.floor (t - T)
      have hn_le : (n : ℝ) ≤ t - T := Nat.floor_le (sub_nonneg.mpr htT)
      have hn_lt : t - T < (n : ℝ) + 1 := Nat.lt_floor_add_one (t - T)
      have ht_nonneg : 0 ≤ t := le_trans hT.le htT
      have h2n_le : (2 * n : ℝ) ≤ t := by
        have := Nat.floor_le ht_nonneg
        rw [hfl] at this
        push_cast at this
        exact this
      have h2n_lt : t < (2 * n : ℝ) + 1 := by
        have := Nat.lt_floor_add_one t
        rw [hfl] at this
        push_cast at this
        exact this
      have h_n_ge : k ≤ n := by
        have h1 : (k : ℝ) < ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
        exact Nat.lt_succ_iff.mp ((Nat.cast_lt (α := ℝ)).mp h1)
      have h_n_le : n ≤ k + 1 := by
        have h1 : (n : ℝ) < ((k + 2 : ℕ) : ℝ) := by push_cast; linarith
        have h2 : n < k + 2 := (Nat.cast_lt (α := ℝ)).mp h1
        omega
      have h_cases : n = k ∨ n = k + 1 := by omega
      rcases h_cases with hnk | hnk
      · left; rw [hnk] at hn_le h2n_lt; exact ⟨by linarith, by linarith⟩
      · right; rw [hnk] at h2n_le hn_lt; push_cast at h2n_le hn_lt; exact ⟨by linarith, by linarith⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · have htT : T ≤ t := by
          have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
          linarith
        have ht_nonneg : 0 ≤ t := le_trans hT.le htT
        have hn : Nat.floor (t - T) = k := by
          rw [Nat.floor_eq_iff (sub_nonneg.mpr htT)]
          exact ⟨by linarith, by linarith⟩
        have hfl : Nat.floor t = 2 * k := by
          rw [Nat.floor_eq_iff ht_nonneg]
          push_cast
          exact ⟨by linarith, by linarith⟩
        exact ⟨htT, by rw [hn, hfl]⟩
      · have htT : T ≤ t := by linarith
        have ht_nonneg : 0 ≤ t := le_trans hT.le htT
        have hn : Nat.floor (t - T) = k + 1 := by
          rw [Nat.floor_eq_iff (sub_nonneg.mpr htT)]
          push_cast
          exact ⟨by linarith, by linarith⟩
        have hfl : Nat.floor t = 2 * (k + 1) := by
          rw [Nat.floor_eq_iff ht_nonneg]
          push_cast
          exact ⟨by linarith, by linarith⟩
        exact ⟨htT, by rw [hn, hfl]⟩
  have h_disj : Disjoint I1 I2 := by
    rw [Set.disjoint_left]
    intro t ht1 ht2
    simp only [Set.mem_Ico, I1, I2] at ht1 ht2
    linarith
  rw [h_set_eq, MeasureTheory.measure_union h_disj measurableSet_Ico]
  rw [Real.volume_Ico, Real.volume_Ico, ← ENNReal.ofReal_add (by linarith) (by linarith)]
  have h_sum : (2 * (k : ℝ) + 1 - (T + k)) + (T + k + 2 - (2 * k + 2)) = 1 := by ring
  rw [h_sum, ENNReal.ofReal_one]

end Thsis.Unit84
