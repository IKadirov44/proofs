import Statements.PutnamBench.Putnam1983A4

open Nat
open PutnamBench

namespace Thsis.Unit137

private lemma neg_one_pow_eq (j : ℕ) (hj : 1 ≤ j) :
    (-1 : ℂ) ^ (3 * j - 1) = (-1 : ℂ) ^ (j + 1) := by
  have h1 : 3 * j - 1 = (j + 1) + 2 * (j - 1) := by omega
  rw [h1, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]

/-- Unit 137: PutnamBench.putnam_1983_a4 (Putnam 1983 A4). Prove exactly this statement; do not change it. -/
theorem proof (k m : ℕ)
(S : ℤ)
(kpos : k > 0)
(hm : m = 6 * k - 1)
(hS : S = ∑ j ∈ Finset.Icc 1 (2 * k - 1), (-1 : ℤ) ^ (j + 1) * choose m (3 * j - 1))
: (S ≠ 0) := by
  let ω : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩
  have hω2 : ω ^ 2 + ω + 1 = 0 := by
    apply Complex.ext
    · simp only [ω, sq, Complex.add_re, Complex.mul_re, Complex.one_re, Complex.zero_re]
      have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
      linarith
    · simp only [ω, sq, Complex.add_im, Complex.mul_im, Complex.one_im, Complex.zero_im]
      ring
  have hω3 : ω ^ 3 = 1 := by
    have h : ω ^ 3 - 1 = (ω - 1) * (ω ^ 2 + ω + 1) := by ring
    rw [hω2, mul_zero] at h
    exact sub_eq_zero.mp h
  have hω_pow_mod : ∀ r : ℕ, ω ^ r = ω ^ (r % 3) := by
    intro r
    have hdiv : r = 3 * (r / 3) + r % 3 := (Nat.div_add_mod r 3).symm
    conv_lhs => rw [hdiv, pow_add, pow_mul, hω3, one_pow, one_mul]
  have hω_sum : ∀ r : ℕ, 1 + ω ^ r + (ω ^ 2) ^ r = if 3 ∣ r then 3 else 0 := by
    intro r
    have hmod : r % 3 = 0 ∨ r % 3 = 1 ∨ r % 3 = 2 := by omega
    rcases hmod with h0 | h1 | h2
    · have hd : 3 ∣ r := Nat.dvd_of_mod_eq_zero h0
      rw [if_pos hd, hω_pow_mod r, h0, pow_zero, ← pow_mul, hω_pow_mod (2 * r)]
      have h20 : (2 * r) % 3 = 0 := by omega
      rw [h20, pow_zero]
      norm_num
    · have hnd : ¬ 3 ∣ r := by omega
      rw [if_neg hnd, hω_pow_mod r, h1, pow_one, ← pow_mul, hω_pow_mod (2 * r)]
      have h22 : (2 * r) % 3 = 2 := by omega
      rw [h22]
      linear_combination hω2
    · have hnd : ¬ 3 ∣ r := by omega
      rw [if_neg hnd, hω_pow_mod r, h2, ← pow_mul, hω_pow_mod (2 * r)]
      have h21 : (2 * r) % 3 = 1 := by omega
      rw [h21, pow_one]
      linear_combination hω2
  have h_binom : ∀ z : ℂ, z * (1 - z) ^ m =
      ∑ r ∈ Finset.range (m + 1), (choose m r : ℂ) * (-1) ^ r * z ^ (r + 1) := by
    intro z
    have h := add_pow (-z) (1 : ℂ) m
    rw [show -z + 1 = 1 - z by ring] at h
    rw [h, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [one_pow, mul_one, show (-z : ℂ) = (-1 : ℂ) * z by ring, mul_pow]
    ring
  have h_total : ω * (1 - ω) ^ m + ω ^ 2 * (1 - ω ^ 2) ^ m =
      ∑ r ∈ Finset.range (m + 1),
        (choose m r : ℂ) * (-1) ^ r * (1 + ω ^ (r + 1) + (ω ^ 2) ^ (r + 1)) := by
    have h0 : (1 : ℂ) * (1 - 1) ^ m = 0 := by
      have hm_pos : m ≠ 0 := by omega
      rw [sub_self, zero_pow hm_pos, mul_zero]
    rw [← zero_add (ω * (1 - ω) ^ m + ω ^ 2 * (1 - ω ^ 2) ^ m), ← h0]
    rw [h_binom 1, h_binom ω, h_binom (ω ^ 2)]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [one_pow]
    ring
  have h_filter : (∑ r ∈ Finset.range (m + 1),
      (choose m r : ℂ) * (-1) ^ r * (1 + ω ^ (r + 1) + (ω ^ 2) ^ (r + 1))) =
      3 * ((S : ℂ) - 1) := by
    have h1 : (∑ r ∈ Finset.range (m + 1),
        (choose m r : ℂ) * (-1) ^ r * (1 + ω ^ (r + 1) + (ω ^ 2) ^ (r + 1))) =
        ∑ r ∈ (Finset.range (m + 1)).filter (fun r => 3 ∣ r + 1),
          3 * ((choose m r : ℂ) * (-1) ^ r) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      rw [hω_sum (r + 1)]
      split_ifs <;> ring
    rw [h1, ← Finset.mul_sum]
    congr 1
    have h_bij : (Finset.range (m + 1)).filter (fun r => 3 ∣ r + 1) =
        (Finset.Icc 1 (2 * k)).image (fun j => 3 * j - 1) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, Finset.mem_Icc]
      constructor
      · rintro ⟨hr_lt, ⟨j, hj⟩⟩
        refine ⟨j, ⟨by omega, by omega⟩, by omega⟩
      · rintro ⟨j, ⟨hj1, hj2⟩, rfl⟩
        exact ⟨by omega, ⟨j, by omega⟩⟩
    rw [h_bij, Finset.sum_image (fun a ha b hb hab => by
      simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb
      omega)]
    have h_top : Finset.Icc 1 (2 * k) = insert (2 * k) (Finset.Icc 1 (2 * k - 1)) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have h_not_mem : 2 * k ∉ Finset.Icc 1 (2 * k - 1) := by
      simp only [Finset.mem_Icc]
      omega
    rw [h_top, Finset.sum_insert h_not_mem]
    have h_last : (choose m (3 * (2 * k) - 1) : ℂ) * (-1) ^ (3 * (2 * k) - 1) = -1 := by
      have h_eq_m : 3 * (2 * k) - 1 = m := by omega
      rw [h_eq_m, Nat.choose_self, Nat.cast_one, one_mul]
      have h_odd : Odd m := ⟨3 * k - 1, by omega⟩
      exact h_odd.neg_one_pow
    have h_rest : (∑ j ∈ Finset.Icc 1 (2 * k - 1), (choose m (3 * j - 1) : ℂ) * (-1) ^ (3 * j - 1)) =
        (S : ℂ) := by
      rw [hS]
      push_cast
      refine Finset.sum_congr rfl (fun j hj => ?_)
      rw [Finset.mem_Icc] at hj
      rw [neg_one_pow_eq j hj.1]
      ring
    rw [h_last, h_rest]
    ring
  have h_eval_rhs : ω * (1 - ω) ^ m + ω ^ 2 * (1 - ω ^ 2) ^ m =
      (-1 : ℂ) ^ (k - 1) * (3 : ℂ) ^ (3 * k) := by
    have h_sq1 : (1 - ω) ^ 2 = -3 * ω := by
      calc (1 - ω) ^ 2 = 1 - 2 * ω + ω ^ 2 := by ring
        _ = (ω ^ 2 + ω + 1) - 3 * ω := by ring
        _ = -3 * ω := by rw [hω2, zero_sub]; ring
    have h_sq2 : (1 - ω ^ 2) ^ 2 = -3 * ω ^ 2 := by
      calc (1 - ω ^ 2) ^ 2 = 1 - 2 * ω ^ 2 + (ω ^ 2) ^ 2 := by ring
        _ = 1 - 2 * ω ^ 2 + ω * ω ^ 3 := by ring
        _ = 1 - 2 * ω ^ 2 + ω := by rw [hω3, mul_one]
        _ = (ω ^ 2 + ω + 1) - 3 * ω ^ 2 := by ring
        _ = -3 * ω ^ 2 := by rw [hω2, zero_sub]; ring
    have h_six1 : (1 - ω) ^ 6 = -27 := by
      calc (1 - ω) ^ 6 = ((1 - ω) ^ 2) ^ 3 := by ring
        _ = (-3 * ω) ^ 3 := by rw [h_sq1]
        _ = -27 * ω ^ 3 := by ring
        _ = -27 := by rw [hω3, mul_one]
    have h_six2 : (1 - ω ^ 2) ^ 6 = -27 := by
      calc (1 - ω ^ 2) ^ 6 = ((1 - ω ^ 2) ^ 2) ^ 3 := by ring
        _ = (-3 * ω ^ 2) ^ 3 := by rw [h_sq2]
        _ = -27 * (ω ^ 3) ^ 2 := by ring
        _ = -27 := by rw [hω3, one_pow, mul_one]
    have hm_split : m = 6 * (k - 1) + 5 := by omega
    have h_pow1 : ω * (1 - ω) ^ m = (-27 : ℂ) ^ (k - 1) * (9 * (1 - ω)) := by
      rw [hm_split, pow_add, pow_mul, h_six1]
      have h5 : ω * (1 - ω) ^ 5 = 9 * (1 - ω) := by
        calc ω * (1 - ω) ^ 5 = ω * (((1 - ω) ^ 2) ^ 2 * (1 - ω)) := by ring
          _ = ω * ((-3 * ω) ^ 2 * (1 - ω)) := by rw [h_sq1]
          _ = 9 * ω ^ 3 * (1 - ω) := by ring
          _ = 9 * (1 - ω) := by rw [hω3, mul_one]
      calc ω * ((-27 : ℂ) ^ (k - 1) * (1 - ω) ^ 5)
          = (-27 : ℂ) ^ (k - 1) * (ω * (1 - ω) ^ 5) := by ring
        _ = (-27 : ℂ) ^ (k - 1) * (9 * (1 - ω)) := by rw [h5]
    have h_pow2 : ω ^ 2 * (1 - ω ^ 2) ^ m = (-27 : ℂ) ^ (k - 1) * (9 * (1 - ω ^ 2)) := by
      rw [hm_split, pow_add, pow_mul, h_six2]
      have h5 : ω ^ 2 * (1 - ω ^ 2) ^ 5 = 9 * (1 - ω ^ 2) := by
        calc ω ^ 2 * (1 - ω ^ 2) ^ 5 = ω ^ 2 * (((1 - ω ^ 2) ^ 2) ^ 2 * (1 - ω ^ 2)) := by ring
          _ = ω ^ 2 * ((-3 * ω ^ 2) ^ 2 * (1 - ω ^ 2)) := by rw [h_sq2]
          _ = 9 * (ω ^ 3) ^ 2 * (1 - ω ^ 2) := by ring
          _ = 9 * (1 - ω ^ 2) := by rw [hω3, one_pow, mul_one]
      calc ω ^ 2 * ((-27 : ℂ) ^ (k - 1) * (1 - ω ^ 2) ^ 5)
          = (-27 : ℂ) ^ (k - 1) * (ω ^ 2 * (1 - ω ^ 2) ^ 5) := by ring
        _ = (-27 : ℂ) ^ (k - 1) * (9 * (1 - ω ^ 2)) := by rw [h5]
    rw [h_pow1, h_pow2, ← mul_add]
    have h_sum12 : 9 * (1 - ω) + 9 * (1 - ω ^ 2) = 27 := by
      linear_combination -9 * hω2
    rw [h_sum12]
    have h_27 : (-27 : ℂ) = (-1 : ℂ) * (3 : ℂ) ^ 3 := by norm_num
    rw [h_27, mul_pow, show (27 : ℂ) = (3 : ℂ) ^ 3 by norm_num, mul_assoc, ← pow_mul, ← pow_add]
    congr 2
    omega
  have h_eq_c : (3 : ℂ) * ((S : ℂ) - 1) = (-1 : ℂ) ^ (k - 1) * (3 : ℂ) ^ (3 * k) := by
    rw [← h_filter, ← h_total, h_eval_rhs]
  have h_eq_c2 : (S : ℂ) - 1 = (-1 : ℂ) ^ (k - 1) * (3 : ℂ) ^ (3 * k - 1) := by
    have h3 : (3 : ℂ) ^ (3 * k) = (3 : ℂ) * (3 : ℂ) ^ (3 * k - 1) := by
      rw [← _root_.pow_succ']
      congr 1; omega
    rw [h3] at h_eq_c
    linear_combination (1 / 3 : ℂ) * h_eq_c
  have h_eq_z : S - 1 = (-1 : ℤ) ^ (k - 1) * 3 ^ (3 * k - 1) := by
    exact_mod_cast h_eq_c2
  have h_pow_ge : (9 : ℤ) ≤ 3 ^ (3 * k - 1) := by
    have h2 : 2 ≤ 3 * k - 1 := by omega
    calc (9 : ℤ) = 3 ^ 2 := by norm_num
      _ ≤ 3 ^ (3 * k - 1) := pow_le_pow_right₀ (by norm_num) h2
  rcases neg_one_pow_eq_or ℤ (k - 1) with hpos | hneg
  · rw [hpos, one_mul] at h_eq_z
    omega
  · rw [hneg, neg_one_mul] at h_eq_z
    omega

end Thsis.Unit137
