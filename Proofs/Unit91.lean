import Statements.PutnamBench.Putnam1972B3

open EuclideanGeometry Filter Topology Set MeasureTheory Metric
open PutnamBench

namespace Thsis.Unit91

/-- Unit 91: PutnamBench.putnam_1972_b3 (Putnam 1972 B3). Prove exactly this statement; do not change it. -/
theorem proof (G : Type*) [Group G]
(A B : G)
(hab : A * B * A = B * A^2 * B ∧ A^3 = 1 ∧ (∃ n : ℤ, n > 0 ∧ B^(2*n - 1) = 1))
: B = 1 := by
  rcases hab with ⟨h1, hA, n, _, hBn⟩
  have hA_mul : A * A ^ 2 = 1 := by
    calc A * A ^ 2 = A ^ 3 := by group
      _ = 1 := hA
  have hA2_mul : A ^ 2 * A = 1 := by
    calc A ^ 2 * A = A ^ 3 := by group
      _ = 1 := hA
  have hA4 : A ^ 2 * A ^ 2 = A := by
    calc A ^ 2 * A ^ 2 = A ^ 3 * A := by group
      _ = 1 * A := by rw [hA]
      _ = A := one_mul A
  have hAB : A * B = B * A ^ 2 * B * A ^ 2 := by
    calc A * B = A * B * (A * A ^ 2) := by rw [hA_mul, mul_one]
      _ = (A * B * A) * A ^ 2 := by group
      _ = B * A ^ 2 * B * A ^ 2 := by rw [h1]
  have hA2BA2 : A ^ 2 * B * A ^ 2 = A * B * A ^ 2 * B * A := by
    calc A ^ 2 * B * A ^ 2 = A * (A * B) * A ^ 2 := by simp only [sq, mul_assoc]
      _ = A * (B * A ^ 2 * B * A ^ 2) * A ^ 2 := by rw [hAB]
      _ = A * B * A ^ 2 * B * (A ^ 2 * A ^ 2) := by group
      _ = A * B * A ^ 2 * B * A := by rw [hA4]
  have hB_eq : B = A ^ 2 * B * A ^ 2 * B * A ^ 2 := by
    calc B = (A * A ^ 2) * B * (A ^ 2 * A) := by rw [hA_mul, hA2_mul, one_mul, mul_one]
      _ = A * (A ^ 2 * B * A ^ 2) * A := by group
      _ = A * (A * B * A ^ 2 * B * A) * A := by rw [hA2BA2]
      _ = (A * A) * B * A ^ 2 * B * (A * A) := by group
      _ = A ^ 2 * B * A ^ 2 * B * A ^ 2 := by simp only [sq]
  have hB2_conj : B ^ 2 = A * B ^ 2 * A ^ 2 := by
    calc B ^ 2 = B * B := sq B
      _ = B * (A ^ 2 * B * A ^ 2 * B * A ^ 2) := by nth_rw 2 [hB_eq]
      _ = (B * A ^ 2 * B) * A ^ 2 * B * A ^ 2 := by group
      _ = (A * B * A) * A ^ 2 * B * A ^ 2 := by rw [h1]
      _ = A * B * (A * A ^ 2) * B * A ^ 2 := by group
      _ = A * B * 1 * B * A ^ 2 := by rw [hA_mul]
      _ = A * B ^ 2 * A ^ 2 := by simp only [sq, mul_assoc, one_mul]
  have hcomm2 : Commute A (B ^ 2) := by
    calc A * B ^ 2 = A * B ^ 2 * (A ^ 2 * A) := by rw [hA2_mul, mul_one]
      _ = (A * B ^ 2 * A ^ 2) * A := by group
      _ = B ^ 2 * A := by rw [← hB2_conj]
  have hB_pow : B = (B ^ 2) ^ n := by
    calc B = B * B ^ (2 * n - 1) := by rw [hBn, mul_one]
      _ = B ^ (1 : ℤ) * B ^ (2 * n - 1) := by rw [zpow_one]
      _ = B ^ (1 + (2 * n - 1)) := by rw [← zpow_add]
      _ = B ^ (2 * n) := by ring_nf
      _ = (B ^ (2 : ℤ)) ^ n := by rw [zpow_mul]
      _ = (B ^ 2) ^ n := by norm_cast
  have hcomm : A * B = B * A := by
    rw [hB_pow]
    exact hcomm2.zpow_right n
  have hfin : B * A ^ 2 = B * A ^ 2 * B := by
    calc B * A ^ 2 = (B * A) * A := by simp only [sq, mul_assoc]
      _ = (A * B) * A := by rw [hcomm]
      _ = B * A ^ 2 * B := h1
  exact left_eq_mul.mp hfin

end Thsis.Unit91
