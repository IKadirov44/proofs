import Statements.PutnamBench.Putnam1967B5

open Nat Topology Filter
open PutnamBench

namespace Thsis.Unit53

private def S (n : ℕ) : ℚ :=
  ∑ i ∈ Finset.range n, (Nat.choose (n + i - 1) i : ℚ) * (2 : ℚ) ^ (-(n : ℤ) - i)

private lemma S_succ_eq (m : ℕ) : S (m + 2) = S (m + 1) := by
  have hS1 : S (m + 1) =
      (∑ j ∈ Finset.range m, (Nat.choose (m + 1 + j) (j + 1) : ℚ) * (2 : ℚ) ^ (-(m + 1 : ℤ) - (j + 1 : ℤ))) +
      (2 : ℚ) ^ (-(m + 1 : ℤ)) := by
    unfold S
    rw [Finset.sum_range_succ']
    simp only [Nat.add_zero, Nat.add_sub_cancel, Nat.choose_zero_right, Nat.cast_one, one_mul,
      Nat.cast_zero, sub_zero]
    congr 1
  have hS2_split : S (m + 2) =
      (∑ j ∈ Finset.range (m + 1), (Nat.choose (m + 1 + j) j : ℚ) * (2 : ℚ) ^ (-(m + 2 : ℤ) - (j + 1 : ℤ))) +
      (∑ j ∈ Finset.range (m + 1), (Nat.choose (m + 1 + j) (j + 1) : ℚ) * (2 : ℚ) ^ (-(m + 2 : ℤ) - (j + 1 : ℤ))) +
      (2 : ℚ) ^ (-(m + 2 : ℤ)) := by
    unfold S
    rw [Finset.sum_range_succ']
    simp only [Nat.add_zero, Nat.choose_zero_right, Nat.cast_one, one_mul,
      Nat.cast_zero, sub_zero]
    rw [← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have hidx : m + 2 + (j + 1) - 1 = m + 1 + j + 1 := by omega
    rw [hidx, Nat.choose_succ_succ]
    push_cast
    ring
  have hpart1 :
      (∑ j ∈ Finset.range (m + 1), (Nat.choose (m + 1 + j) j : ℚ) * (2 : ℚ) ^ (-(m + 2 : ℤ) - (j + 1 : ℤ))) =
      (1 / 2 : ℚ) * (S (m + 2) - (Nat.choose (2 * m + 2) (m + 1) : ℚ) * (2 : ℚ) ^ (-(2 * m + 3 : ℤ))) := by
    have hS2_last : S (m + 2) =
        (∑ j ∈ Finset.range (m + 1), (Nat.choose (m + 1 + j) j : ℚ) * (2 : ℚ) ^ (-(m + 2 : ℤ) - j)) +
        (Nat.choose (2 * m + 2) (m + 1) : ℚ) * (2 : ℚ) ^ (-(2 * m + 3 : ℤ)) := by
      unfold S
      rw [Finset.sum_range_succ]
      congr 1
      · refine Finset.sum_congr rfl fun j _ => ?_
        have hidx : m + 2 + j - 1 = m + 1 + j := by omega
        rw [hidx]
        push_cast
        rfl
      · have hidx : m + 2 + (m + 1) - 1 = 2 * m + 2 := by omega
        rw [hidx]
        push_cast
        congr 2
        ring
    rw [hS2_last, add_sub_cancel_right, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hpow : (2 : ℚ) ^ (-(m + 2 : ℤ) - (j + 1 : ℤ)) = (1 / 2 : ℚ) * (2 : ℚ) ^ (-(m + 2 : ℤ) - j) := by
      have hexp : -(m + 2 : ℤ) - (j + 1 : ℤ) = (-1 : ℤ) + (-(m + 2 : ℤ) - j) := by omega
      rw [hexp, zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
      norm_num
    rw [hpow]
    ring
  have hpart2 :
      (∑ j ∈ Finset.range (m + 1), (Nat.choose (m + 1 + j) (j + 1) : ℚ) * (2 : ℚ) ^ (-(m + 2 : ℤ) - (j + 1 : ℤ))) +
      (2 : ℚ) ^ (-(m + 2 : ℤ)) =
      (1 / 2 : ℚ) * S (m + 1) + (Nat.choose (2 * m + 1) (m + 1) : ℚ) * (2 : ℚ) ^ (-(2 * m + 3 : ℤ)) := by
    rw [Finset.sum_range_succ, hS1, mul_add, Finset.mul_sum]
    have hsum_eq :
        (∑ j ∈ Finset.range m, (Nat.choose (m + 1 + j) (j + 1) : ℚ) * (2 : ℚ) ^ (-(m + 2 : ℤ) - (j + 1 : ℤ))) =
        ∑ j ∈ Finset.range m, (1 / 2 : ℚ) * ((Nat.choose (m + 1 + j) (j + 1) : ℚ) * (2 : ℚ) ^ (-(m + 1 : ℤ) - (j + 1 : ℤ))) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have hpow : (2 : ℚ) ^ (-(m + 2 : ℤ) - (j + 1 : ℤ)) = (1 / 2 : ℚ) * (2 : ℚ) ^ (-(m + 1 : ℤ) - (j + 1 : ℤ)) := by
        have hexp : -(m + 2 : ℤ) - (j + 1 : ℤ) = (-1 : ℤ) + (-(m + 1 : ℤ) - (j + 1 : ℤ)) := by omega
        rw [hexp, zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
        norm_num
      rw [hpow]
      ring
    have hpow2 : (2 : ℚ) ^ (-(m + 2 : ℤ)) = (1 / 2 : ℚ) * (2 : ℚ) ^ (-(m + 1 : ℤ)) := by
      have hexp : -(m + 2 : ℤ) = (-1 : ℤ) + -(m + 1 : ℤ) := by omega
      rw [hexp, zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
      norm_num
    have hlast : m + 1 + m = 2 * m + 1 := by omega
    have hexp_last : -(m + 2 : ℤ) - ((m : ℤ) + 1) = -(2 * m + 3 : ℤ) := by omega
    rw [hsum_eq, hpow2, hlast]
    have hcast_last : (-(m + 2 : ℤ) - (↑m + 1 : ℤ)) = -(2 * ↑m + 3 : ℤ) := by omega
    rw [hcast_last]
    ring
  have hbinom : Nat.choose (2 * m + 2) (m + 1) = 2 * Nat.choose (2 * m + 1) (m + 1) := by
    have h1 : Nat.choose (2 * m + 2) (m + 1) = Nat.choose (2 * m + 1) m + Nat.choose (2 * m + 1) (m + 1) :=
      Nat.choose_succ_succ (2 * m + 1) m
    have hsym : Nat.choose (2 * m + 1) m = Nat.choose (2 * m + 1) (m + 1) := by
      have h := Nat.choose_symm (show m ≤ 2 * m + 1 by omega)
      have hsub : 2 * m + 1 - m = m + 1 := by omega
      rw [hsub] at h
      exact h.symm
    omega
  have hbinomQ : (Nat.choose (2 * m + 2) (m + 1) : ℚ) = 2 * (Nat.choose (2 * m + 1) (m + 1) : ℚ) := by
    exact_mod_cast hbinom
  rw [add_assoc, hpart1, hpart2, hbinomQ] at hS2_split
  linarith

/-- Unit 53: PutnamBench.putnam_1967_b5 (Putnam 1967 B5). Prove exactly this statement; do not change it. -/
theorem proof (n : ℕ)
(hn : n > 0)
: (1 : ℚ)/2 = ∑ i ∈ Finset.range n, (Nat.choose (n + i - 1) i) * (2 : ℚ)^(-(n : ℤ) - i) := by
  change (1 : ℚ) / 2 = S n
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  induction m with
  | zero =>
    unfold S
    norm_num
  | succ m ih =>
    rw [S_succ_eq m]
    exact ih (Nat.succ_pos m)

end Thsis.Unit53
