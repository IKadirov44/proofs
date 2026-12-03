import Statements.PutnamBench.Putnam1968A4

open Finset
open PutnamBench

namespace Thsis.Unit58

/-- Unit 58: PutnamBench.putnam_1968_a4 (Putnam 1968 A4). Prove exactly this statement; do not change it. -/
theorem proof (n : ℕ)
(S : Fin n → (EuclideanSpace ℝ (Fin 3)))
(hS : ∀ i : Fin n, dist 0 (S i) = 1)
: ∑ i : Fin n, ∑ j : Fin n, (if i < j then (dist (S i) (S j))^2 else (0 : ℝ)) ≤ n^2 := by
  have hnorm : ∀ i : Fin n, ‖S i‖ = 1 := by
    intro i
    have h := hS i
    rwa [dist_zero_left] at h
  have hdouble :
      2 * (∑ i : Fin n, ∑ j : Fin n, (if i < j then (dist (S i) (S j)) ^ 2 else (0 : ℝ))) =
      ∑ i : Fin n, ∑ j : Fin n, (dist (S i) (S j)) ^ 2 := by
    have hswap :
        (∑ i : Fin n, ∑ j : Fin n, (if i < j then (dist (S i) (S j)) ^ 2 else (0 : ℝ))) =
        ∑ i : Fin n, ∑ j : Fin n, (if j < i then (dist (S j) (S i)) ^ 2 else (0 : ℝ)) := by
      rw [Finset.sum_comm]
    rw [two_mul]
    nth_rw 2 [hswap]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · have hnot : ¬ j < i := not_lt.mpr (le_of_lt hlt)
      simp [hlt, hnot]
    · simp [dist_self]
    · have hnot : ¬ i < j := not_lt.mpr (le_of_lt hgt)
      simp [hgt, hnot, dist_comm]
  have hsum :
      ∑ i : Fin n, ∑ j : Fin n, (dist (S i) (S j)) ^ 2 =
      2 * (n : ℝ) ^ 2 - 2 * inner ℝ (∑ i : Fin n, S i) (∑ j : Fin n, S j) := by
    have hterm : ∀ i j : Fin n,
        (dist (S i) (S j)) ^ 2 = 2 - 2 * inner ℝ (S i) (S j) := by
      intro i j
      rw [dist_eq_norm, norm_sub_sq_real, hnorm i, hnorm j]
      ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rw [sum_inner]
    simp_rw [inner_sum]
    ring
  have hnonneg : 0 ≤ inner ℝ (∑ i : Fin n, S i) (∑ j : Fin n, S j) :=
    real_inner_self_nonneg
  linarith

end Thsis.Unit58
