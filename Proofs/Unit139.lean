import Statements.PutnamBench.Putnam1983B6

open Nat Filter Topology Real Polynomial
open PutnamBench

namespace Thsis.Unit139

/-- Unit 139: PutnamBench.putnam_1983_b6 (Putnam 1983 B6). Prove exactly this statement; do not change it. -/
theorem proof (n : ℕ)
(npos : n > 0)
(α : ℂ)
(hα : α ^ (2 ^ n + 1) - 1 = 0 ∧ α ≠ 1)
: (∃ p q : Polynomial ℤ, (aeval α p) ^ 2 + (aeval α q) ^ 2 = -1) := by
  have h_prod_sq : ∀ k : ℕ, ∃ A B : Polynomial ℤ,
      A ^ 2 + B ^ 2 = ∏ j ∈ Finset.range k, (1 + X ^ (2 ^ (j + 1))) := by
    intro k
    induction k with
    | zero =>
      exact ⟨1, 0, by simp⟩
    | succ k ih =>
      rcases ih with ⟨A, B, hAB⟩
      refine ⟨A - B * X ^ (2 ^ k), A * X ^ (2 ^ k) + B, ?_⟩
      rw [Finset.prod_range_succ, ← hAB]
      have h_pow : (X ^ (2 ^ k) : Polynomial ℤ) ^ 2 = X ^ (2 ^ (k + 1)) := by
        rw [← pow_mul, mul_comm (2 ^ k) 2, ← pow_succ']
      calc (A - B * X ^ (2 ^ k)) ^ 2 + (A * X ^ (2 ^ k) + B) ^ 2
          = (A ^ 2 + B ^ 2) * (1 + (X ^ (2 ^ k)) ^ 2) := by ring
        _ = (A ^ 2 + B ^ 2) * (1 + X ^ (2 ^ (k + 1))) := by rw [h_pow]
  rcases h_prod_sq n with ⟨A, B, hAB⟩
  refine ⟨X * A, X * B, ?_⟩
  have h_eval : (aeval α (X * A)) ^ 2 + (aeval α (X * B)) ^ 2 =
      α ^ 2 * ∏ j ∈ Finset.range n, (1 + α ^ (2 ^ (j + 1))) := by
    have h1 : (X * A) ^ 2 + (X * B) ^ 2 = X ^ 2 * (A ^ 2 + B ^ 2) := by ring
    calc (aeval α (X * A)) ^ 2 + (aeval α (X * B)) ^ 2
        = aeval α ((X * A) ^ 2 + (X * B) ^ 2) := by simp
      _ = aeval α (X ^ 2 * ∏ j ∈ Finset.range n, (1 + X ^ (2 ^ (j + 1)))) := by rw [h1, hAB]
      _ = α ^ 2 * ∏ j ∈ Finset.range n, (1 + α ^ (2 ^ (j + 1))) := by
          simp [map_prod, map_add, map_pow]
  rw [h_eval]
  have hα_pow : α ^ (2 ^ n + 1) = 1 := sub_eq_zero.mp hα.1
  have hα_ne_neg1 : α ≠ -1 := by
    intro h
    rw [h] at hα_pow
    have h_odd : Odd (2 ^ n + 1) := by
      have h_even : Even (2 ^ n) := even_iff_two_dvd.mpr (dvd_pow_self 2 npos.ne')
      exact h_even.add_one
    rw [h_odd.neg_one_pow] at hα_pow
    norm_num at hα_pow
  have h_sq_ne : 1 - α ^ 2 ≠ 0 := by
    intro h
    have h1 : α ^ 2 = 1 := (sub_eq_zero.mp h).symm
    rcases sq_eq_one_iff.mp h1 with hpos | hneg
    · exact hα.2 hpos
    · exact hα_ne_neg1 hneg
  have h_tel : ∀ k : ℕ, (1 - α ^ 2) * ∏ j ∈ Finset.range k, (1 + α ^ (2 ^ (j + 1))) =
      1 - α ^ (2 ^ (k + 1)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ, ← mul_assoc, ih]
      have h_pow : (α ^ (2 ^ (k + 1))) ^ 2 = α ^ (2 ^ (k + 1 + 1)) := by
        rw [← pow_mul, mul_comm (2 ^ (k + 1)) 2, ← pow_succ']
      calc (1 - α ^ (2 ^ (k + 1))) * (1 + α ^ (2 ^ (k + 1)))
          = 1 - (α ^ (2 ^ (k + 1))) ^ 2 := by ring
        _ = 1 - α ^ (2 ^ (k + 1 + 1)) := by rw [h_pow]
  have h_mul : (1 - α ^ 2) * (α ^ 2 * ∏ j ∈ Finset.range n, (1 + α ^ (2 ^ (j + 1)))) =
      (1 - α ^ 2) * (-1) := by
    rw [← mul_assoc, mul_comm (1 - α ^ 2) (α ^ 2), mul_assoc, h_tel n]
    have h_exp : α ^ 2 * α ^ (2 ^ (n + 1)) = 1 := by
      rw [← pow_add]
      have h_eq : 2 + 2 ^ (n + 1) = (2 ^ n + 1) * 2 := by
        rw [pow_succ]; ring
      rw [h_eq, pow_mul, hα_pow, one_pow]
    calc α ^ 2 * (1 - α ^ (2 ^ (n + 1))) = α ^ 2 - α ^ 2 * α ^ (2 ^ (n + 1)) := by ring
      _ = α ^ 2 - 1 := by rw [h_exp]
      _ = (1 - α ^ 2) * (-1) := by ring
  exact mul_left_cancel₀ h_sq_ne h_mul

end Thsis.Unit139
