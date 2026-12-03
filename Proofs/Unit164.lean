import Statements.PutnamBench.Putnam1992B2

open Topology Filter Nat Function Polynomial
open PutnamBench

namespace Thsis.Unit164

/-- Unit 164: PutnamBench.putnam_1992_b2 (Putnam 1992 B2). Prove exactly this statement; do not change it. -/
theorem proof (Q : ℕ → ℕ → ℕ)
    (hQ : Q = fun n k ↦ coeff ((1 + X + X ^ 2 + X ^ 3) ^ n) k)
    (n k : ℕ) :
    Q n k = ∑ j ∈ Finset.Iic k, choose n j * (if 2 * j ≤ k then choose n (k - 2 * j) else 0) := by
  rw [hQ]; dsimp only
  have hpoly : (1 + X + X ^ 2 + X ^ 3 : ℕ[X]) = (1 + X ^ 2) * (1 + X) := by ring
  rw [hpoly, mul_pow]
  have hexp : (1 + X ^ 2 : ℕ[X]) ^ n = ∑ j ∈ Finset.range (n + 1), (choose n j : ℕ[X]) * X ^ (2 * j) := by
    rw [add_comm (1 : ℕ[X]) (X ^ 2), add_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [one_pow, mul_one, ← pow_mul, mul_comm]
  rw [hexp, Finset.sum_mul, finsetSum_coeff]
  have hterm : ∀ j : ℕ, coeff (((choose n j : ℕ[X]) * X ^ (2 * j)) * (1 + X) ^ n) k =
      choose n j * (if 2 * j ≤ k then choose n (k - 2 * j) else 0) := by
    intro j
    rw [mul_assoc, ← C_eq_natCast, coeff_C_mul, mul_comm (X ^ (2 * j)), coeff_mul_X_pow']
    split_ifs with h
    · congr 1
      rw [add_comm 1 X, coeff_X_add_one_pow]
      simp
    · rfl
  simp_rw [hterm]
  let f : ℕ → ℕ := fun j => choose n j * (if 2 * j ≤ k then choose n (k - 2 * j) else 0)
  change ∑ j ∈ Finset.range (n + 1), f j = ∑ j ∈ Finset.Iic k, f j
  let M := max (n + 1) (k + 1)
  have h1 : ∑ j ∈ Finset.range (n + 1), f j = ∑ j ∈ Finset.range M, f j := by
    refine Finset.sum_subset (Finset.range_mono (le_max_left _ _)) fun j _ hj => ?_
    rw [Finset.mem_range, not_lt] at hj
    dsimp [f]
    rw [choose_eq_zero_of_lt (by omega), zero_mul]
  have h2 : ∑ j ∈ Finset.Iic k, f j = ∑ j ∈ Finset.range M, f j := by
    refine Finset.sum_subset (fun j hj => Finset.mem_range.mpr (by rw [Finset.mem_Iic] at hj; omega)) fun j _ hj => ?_
    rw [Finset.mem_Iic, not_le] at hj
    dsimp [f]
    rw [if_neg (by omega), mul_zero]
  exact h1.trans h2.symm

end Thsis.Unit164
