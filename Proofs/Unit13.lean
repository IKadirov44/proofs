import Statements.PutnamBench.Putnam1963B5

open Topology Filter Polynomial
open PutnamBench

namespace Thsis.Unit13

/-- Unit 13: PutnamBench.putnam_1963_b5 (Putnam 1963 B5). Prove exactly this statement; do not change it. -/
theorem proof (a : ℤ → ℝ)
(haineq : ∀ n ≥ 1, ∀ k : ℤ, (n ≤ k ∧ k ≤ 2 * n) → (0 ≤ a k ∧ a k ≤ 100 * a n))
(haseries : ∃ S : ℝ, Tendsto (fun N : ℕ => ∑ n : Fin N, a n) atTop (𝓝 S))
: Tendsto (fun n : ℤ => n * a n) atTop (𝓝 0) := by
  rcases haseries with ⟨S, hS⟩
  let F : ℕ → ℝ := fun N => ∑ n ∈ Finset.range N, a (n : ℤ)
  have hF : Tendsto F atTop (𝓝 S) := by
    have hEq : F = fun N : ℕ => ∑ n : Fin N, a (n : ℤ) := by
      ext N
      dsimp [F]
      rw [Fin.sum_univ_eq_sum_range (fun n : ℕ => a (n : ℤ))]
    rwa [hEq]
  have hF1 : Tendsto (fun K : ℕ => F (K + 1)) atTop (𝓝 S) :=
    hF.comp (tendsto_add_atTop_nat 1)
  have hF2 : Tendsto (fun K : ℕ => F (K / 2 + 1)) atTop (𝓝 S) := by
    apply hF.comp
    rw [tendsto_atTop_atTop]
    intro b
    refine ⟨2 * b, fun K hK => by omega⟩
  have hdiff : Tendsto (fun K : ℕ => 200 * (F (K + 1) - F (K / 2 + 1))) atTop (𝓝 0) := by
    have h0 : Tendsto (fun K : ℕ => 200 * (F (K + 1) - F (K / 2 + 1))) atTop (𝓝 (200 * (S - S))) :=
      (hF1.sub hF2).const_mul 200
    simpa using h0
  rw [Metric.tendsto_atTop] at hdiff ⊢
  intro ε hε
  rcases hdiff ε hε with ⟨N₀, hN₀⟩
  refine ⟨(max N₀ 2 : ℕ), fun k hk => ?_⟩
  set K : ℕ := k.toNat
  have hK_eq : (K : ℤ) = k := Int.toNat_of_nonneg (by omega)
  have hK_ge : max N₀ 2 ≤ K := by omega
  have hK_N0 : N₀ ≤ K := le_trans (le_max_left _ _) hK_ge
  have hK_2 : 2 ≤ K := le_trans (le_max_right _ _) hK_ge
  have haK_nonneg : 0 ≤ a k := (haineq k (by omega) k (by omega)).1
  have hK_real : (K : ℝ) = (k : ℝ) := by exact_mod_cast hK_eq
  have hcard : (K : ℝ) ≤ 2 * ((Finset.Ico (K / 2 + 1) (K + 1)).card : ℝ) := by
    rw [Nat.card_Ico]
    have hnat : K ≤ 2 * (K + 1 - (K / 2 + 1)) := by omega
    exact_mod_cast hnat
  have hsum_le : ((Finset.Ico (K / 2 + 1) (K + 1)).card : ℝ) * a k ≤
      100 * ∑ n ∈ Finset.Ico (K / 2 + 1) (K + 1), a (n : ℤ) := by
    rw [Finset.mul_sum, ← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro n hn
    rw [Finset.mem_Ico] at hn
    exact (haineq (n : ℤ) (by omega) k (by omega)).2
  have hsum_eq : ∑ n ∈ Finset.Ico (K / 2 + 1) (K + 1), a (n : ℤ) = F (K + 1) - F (K / 2 + 1) := by
    dsimp [F]
    have hle : K / 2 + 1 ≤ K + 1 := by omega
    linarith [Finset.sum_range_add_sum_Ico (fun n : ℕ => a (n : ℤ)) hle]
  have hprod_le : (k : ℝ) * a k ≤ 200 * (F (K + 1) - F (K / 2 + 1)) := by
    rw [← hK_real]
    calc (K : ℝ) * a k ≤ 2 * ((Finset.Ico (K / 2 + 1) (K + 1)).card : ℝ) * a k :=
          mul_le_mul_of_nonneg_right hcard haK_nonneg
      _ = 2 * (((Finset.Ico (K / 2 + 1) (K + 1)).card : ℝ) * a k) := by ring
      _ ≤ 2 * (100 * ∑ n ∈ Finset.Ico (K / 2 + 1) (K + 1), a (n : ℤ)) := by linarith
      _ = 200 * (F (K + 1) - F (K / 2 + 1)) := by rw [hsum_eq]; ring
  have hprod_nonneg : 0 ≤ (k : ℝ) * a k := by
    rw [← hK_real]
    exact mul_nonneg (Nat.cast_nonneg K) haK_nonneg
  have hdist := hN₀ K hK_N0
  rw [Real.dist_eq, sub_zero] at hdist ⊢
  rw [abs_of_nonneg hprod_nonneg]
  have hle_abs : 200 * (F (K + 1) - F (K / 2 + 1)) ≤ |200 * (F (K + 1) - F (K / 2 + 1))| := le_abs_self _
  linarith

end Thsis.Unit13

