import Statements.PutnamBench.Putnam1962B5

open MeasureTheory
open PutnamBench

namespace Thsis.Unit8

private lemma pow_trapezoid_ineq (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (m : ℕ) (hm : 2 ≤ m) :
    (b ^ (m + 1) - a ^ (m + 1)) < (m + 1 : ℝ) * (b - a) * ((a ^ m + b ^ m) / 2) := by
  have hb : 0 < b := lt_of_le_of_lt ha hab
  have hba : 0 < b - a := sub_pos.mpr hab
  have hdiff : b ^ (m + 1) - a ^ (m + 1) = (b - a) * ∑ j ∈ Finset.range (m + 1), a ^ j * b ^ (m - j) := by
    have h := geom_sum₂_mul b a (m + 1)
    simp only [Nat.add_sub_cancel] at h
    have h1 : ∑ i ∈ Finset.range (m + 1), b ^ i * a ^ (m - i) =
        ∑ j ∈ Finset.range (m + 1), a ^ j * b ^ (m - j) := by
      rw [← Finset.sum_range_reflect (fun j => a ^ j * b ^ (m - j)) (m + 1)]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
      rw [Nat.sub_sub_self hj', mul_comm]
    rw [h1] at h
    linarith
  rw [hdiff]
  have hsum : 2 * ∑ j ∈ Finset.range (m + 1), a ^ j * b ^ (m - j) < (m + 1 : ℝ) * (a ^ m + b ^ m) := by
    have hpair : 2 * ∑ j ∈ Finset.range (m + 1), a ^ j * b ^ (m - j) =
        ∑ j ∈ Finset.range (m + 1), (a ^ j * b ^ (m - j) + a ^ (m - j) * b ^ j) := by
      rw [two_mul, Finset.sum_add_distrib]
      congr 1
      rw [← Finset.sum_range_reflect (fun j => a ^ j * b ^ (m - j)) (m + 1)]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
      rw [Nat.sub_sub_self hj', mul_comm]
    rw [hpair]
    have hconst : (m + 1 : ℝ) * (a ^ m + b ^ m) = ∑ _j ∈ Finset.range (m + 1), (a ^ m + b ^ m) := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast
      ring
    rw [hconst]
    refine Finset.sum_lt_sum ?_ ?_
    · intro j hj
      have hj' : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have h1 : 0 ≤ (b ^ j - a ^ j) * (b ^ (m - j) - a ^ (m - j)) := by
        apply mul_nonneg <;> exact sub_nonneg.mpr (pow_le_pow_left₀ ha hab.le _)
      have h2 : a ^ j * b ^ (m - j) + a ^ (m - j) * b ^ j =
          a ^ m + b ^ m - (b ^ j - a ^ j) * (b ^ (m - j) - a ^ (m - j)) := by
        have hjm : j + (m - j) = m := Nat.add_sub_of_le hj'
        have ha_split : a ^ j * a ^ (m - j) = a ^ m := by rw [← pow_add, hjm]
        have hb_split : b ^ j * b ^ (m - j) = b ^ m := by rw [← pow_add, hjm]
        linarith
      linarith
    · refine ⟨1, Finset.mem_range.mpr (by omega), ?_⟩
      have h1 : 0 < (b ^ 1 - a ^ 1) * (b ^ (m - 1) - a ^ (m - 1)) := by
        apply mul_pos
        · simpa using hba
        · exact sub_pos.mpr (pow_lt_pow_left₀ hab ha (by omega))
      have hjm : 1 + (m - 1) = m := Nat.add_sub_of_le (by omega)
      have ha_split : a ^ 1 * a ^ (m - 1) = a ^ m := by rw [← pow_add, hjm]
      have hb_split : b ^ 1 * b ^ (m - 1) = b ^ m := by rw [← pow_add, hjm]
      linarith
  nlinarith

/-- Unit 8: PutnamBench.putnam_1962_b5 (Putnam 1962 B5). Prove exactly this statement; do not change it. -/
theorem proof (n : ℤ)
(ng1 : n > 1)
: (3 * (n : ℝ) + 1) / (2 * n + 2) < ∑ i : Finset.Icc 1 n, ((i : ℝ) / n) ^ (n : ℝ) ∧ ∑ i : Finset.Icc 1 n, ((i : ℝ) / n) ^ (n : ℝ) < 2 := by
  set m : ℕ := n.toNat
  have hm2 : 2 ≤ m := by omega
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hn_eq : (n : ℝ) = (m : ℝ) := by
    have : (m : ℤ) = n := Int.toNat_of_nonneg (by omega)
    exact_mod_cast this.symm
  have hsum_eq : ∑ i : Finset.Icc 1 n, ((i : ℝ) / n) ^ (n : ℝ) =
      ∑ k ∈ Finset.range m, (((k + 1 : ℕ) : ℝ) / m) ^ m := by
    have hcoe : ∑ i : Finset.Icc 1 n, ((i : ℝ) / n) ^ (n : ℝ) =
        ∑ i ∈ Finset.Icc 1 n, ((i : ℝ) / n) ^ (n : ℝ) :=
      Finset.sum_coe_sort (Finset.Icc 1 n) (fun i : ℤ => ((i : ℝ) / n) ^ (n : ℝ))
    rw [hcoe]
    refine Finset.sum_bij (fun i _ => (i - 1).toNat) ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_Icc] at hi
      rw [Finset.mem_range]
      omega
    · intro i hi j hj hij
      rw [Finset.mem_Icc] at hi hj
      omega
    · intro k hk
      rw [Finset.mem_range] at hk
      refine ⟨(k : ℤ) + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro i hi
      rw [Finset.mem_Icc] at hi
      have hik : ((i - 1).toNat + 1 : ℕ) = i := by omega
      have hik_r : (((i - 1).toNat + 1 : ℕ) : ℝ) = (i : ℝ) := by exact_mod_cast hik
      rw [hn_eq, Real.rpow_natCast, hik_r]
  rw [hsum_eq, hn_eq]
  constructor
  · set S := ∑ k ∈ Finset.range m, (((k + 1 : ℕ) : ℝ) / m) ^ m
    have h_shift : ∑ k ∈ Finset.range m, ((k : ℝ) / m) ^ m = S - 1 := by
      have h0 : ∑ k ∈ Finset.range m, ((k : ℝ) / m) ^ m =
          ((0 : ℝ) / m) ^ m + ∑ k ∈ Finset.range (m - 1), (((k + 1 : ℕ) : ℝ) / m) ^ m := by
        nth_rw 1 [← Nat.sub_add_cancel (by omega : 1 ≤ m)]
        rw [Finset.sum_range_succ']
        simp only [Nat.cast_zero, add_comm]
      have h1 : S = (∑ k ∈ Finset.range (m - 1), (((k + 1 : ℕ) : ℝ) / m) ^ m) + (((m : ℕ) : ℝ) / m) ^ m := by
        dsimp [S]
        nth_rw 1 [← Nat.sub_add_cancel (by omega : 1 ≤ m)]
        rw [Finset.sum_range_succ, Nat.sub_add_cancel (by omega : 1 ≤ m)]
      have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
      have h0_val : ((0 : ℝ) / m) ^ m = 0 := by simp [zero_pow (by omega : m ≠ 0)]
      have hm_val : (((m : ℕ) : ℝ) / m) ^ m = 1 := by simp [div_self hm_ne]
      linarith
    have h_ineq : ∀ k ∈ Finset.range m,
        (((k + 1 : ℕ) : ℝ) / m) ^ (m + 1) - ((k : ℝ) / m) ^ (m + 1) <
        (m + 1 : ℝ) * (1 / m) * ((((k : ℝ) / m) ^ m + (((k + 1 : ℕ) : ℝ) / m) ^ m) / 2) := by
      intro k hk
      have ha : 0 ≤ (k : ℝ) / m := div_nonneg (Nat.cast_nonneg k) hm_pos.le
      have hab : (k : ℝ) / m < ((k + 1 : ℕ) : ℝ) / m := by
        apply div_lt_div_of_pos_right _ hm_pos
        exact_mod_cast Nat.lt_succ_self k
      have hdiff : ((k + 1 : ℕ) : ℝ) / m - (k : ℝ) / m = 1 / m := by
        push_cast
        ring
      have h := pow_trapezoid_ineq ((k : ℝ) / m) (((k + 1 : ℕ) : ℝ) / m) ha hab m hm2
      rwa [hdiff] at h
    have hsum_lt := Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr (by omega)⟩ h_ineq
    have h_tele : ∑ k ∈ Finset.range m, ((((k + 1 : ℕ) : ℝ) / m) ^ (m + 1) - ((k : ℝ) / m) ^ (m + 1)) = 1 := by
      rw [Finset.sum_range_sub (fun k => ((k : ℝ) / m) ^ (m + 1)) m]
      simp [div_self hm_pos.ne', zero_pow (by omega : m + 1 ≠ 0)]
    rw [h_tele, ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib, h_shift] at hsum_lt
    have hm1_pos : (0 : ℝ) < m + 1 := by positivity
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [mul_div_cancel₀ (1 : ℝ) hm_pos.ne']
  · have h_reflect : ∑ k ∈ Finset.range m, (((k + 1 : ℕ) : ℝ) / m) ^ m =
        ∑ j ∈ Finset.range m, (1 - (j : ℝ) / m) ^ m := by
      rw [← Finset.sum_range_reflect (fun k => (((k + 1 : ℕ) : ℝ) / m) ^ m) m]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j < m := Finset.mem_range.mp hj
      have hsub : m - 1 - j + 1 = m - j := by omega
      rw [hsub]
      congr 1
      have : ((m - j : ℕ) : ℝ) = (m : ℝ) - (j : ℝ) := by
        exact_mod_cast (Nat.cast_sub hj'.le : ((m - j : ℕ) : ℤ) = (m : ℤ) - (j : ℤ))
      rw [this, sub_div, div_self hm_pos.ne']
    rw [h_reflect]
    have h_term : ∀ j ∈ Finset.range m, (1 - (j : ℝ) / m) ^ m ≤ (Real.exp (-1)) ^ j := by
      intro j hj
      have hj' : j < m := Finset.mem_range.mp hj
      have h1 : 0 ≤ 1 - (j : ℝ) / m := by
        rw [sub_nonneg, div_le_one hm_pos]
        exact_mod_cast hj'.le
      have h2 : 1 - (j : ℝ) / m ≤ Real.exp (-((j : ℝ) / m)) := by
        have := Real.add_one_le_exp (-((j : ℝ) / m))
        linarith
      calc (1 - (j : ℝ) / m) ^ m
          ≤ (Real.exp (-((j : ℝ) / m))) ^ m := pow_le_pow_left₀ h1 h2 m
        _ = Real.exp ((m : ℝ) * (-((j : ℝ) / m))) := by rw [← Real.exp_nat_mul]
        _ = Real.exp ((j : ℝ) * (-1)) := by
            congr 1
            field_simp [hm_pos.ne']
        _ = (Real.exp (-1)) ^ j := by rw [Real.exp_nat_mul]
    have hsum_le : ∑ j ∈ Finset.range m, (1 - (j : ℝ) / m) ^ m ≤
        ∑ j ∈ Finset.range m, (Real.exp (-1)) ^ j := Finset.sum_le_sum h_term
    have hexp_gt2 : 2 < Real.exp 1 := by
      have := Real.add_one_lt_exp (one_ne_zero)
      linarith
    have hr_pos : 0 < Real.exp (-1) := Real.exp_pos (-1)
    have hr_lt1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have hgeom : ∑ j ∈ Finset.range m, (Real.exp (-1)) ^ j =
        (1 - (Real.exp (-1)) ^ m) / (1 - Real.exp (-1)) := by
      rw [geom_sum_eq hr_lt1.ne m, ← neg_div_neg_eq, neg_sub, neg_sub]
    have hbound : (1 - (Real.exp (-1)) ^ m) / (1 - Real.exp (-1)) < 2 := by
      have hnum : 1 - (Real.exp (-1)) ^ m < 1 := by
        linarith [pow_pos hr_pos m]
      have hden : 1 / 2 < 1 - Real.exp (-1) := by
        rw [Real.exp_neg]
        have : (Real.exp 1)⁻¹ < 1 / 2 := by
          rw [one_div]
          exact inv_strictAnti₀ (by norm_num) hexp_gt2
        linarith
      rw [div_lt_iff₀ (by linarith)]
      linarith
    linarith [hsum_le, hgeom, hbound]

end Thsis.Unit8

