import Statements.PutnamBench.Putnam1972B4

open EuclideanGeometry Filter Topology Set MeasureTheory Metric
open PutnamBench

namespace Thsis.Unit92

/-- Unit 92: PutnamBench.putnam_1972_b4 (Putnam 1972 B4). Prove exactly this statement; do not change it. -/
theorem proof (n : ℕ)
(hn : n > 1)
(vars : ℤ → ℤ → ℤ → (Fin 3 → ℤ))
(hvars : vars = fun a b c ↦ fun i ↦ ite (i = 0) a (ite (i = 1) b c))
: ∃ P : MvPolynomial (Fin 3) ℤ, ∀ x : ℤ, x = MvPolynomial.eval (vars (x^n) (x^(n+1)) (x + x^(n+2))) P := by
  refine ⟨MvPolynomial.X 2 * (∑ j ∈ Finset.range (n - 1), (-MvPolynomial.X 1) ^ j) +
    MvPolynomial.C ((-1 : ℤ) ^ (n - 1)) * (MvPolynomial.X 0) ^ n, ?_⟩
  intro x
  have hv0 : vars (x ^ n) (x ^ (n + 1)) (x + x ^ (n + 2)) 0 = x ^ n := by rw [hvars]; rfl
  have hv1 : vars (x ^ n) (x ^ (n + 1)) (x + x ^ (n + 2)) 1 = x ^ (n + 1) := by rw [hvars]; rfl
  have hv2 : vars (x ^ n) (x ^ (n + 1)) (x + x ^ (n + 2)) 2 = x + x ^ (n + 2) := by rw [hvars]; rfl
  simp only [map_add, map_mul, map_sum, map_pow, map_neg, MvPolynomial.eval_X, MvPolynomial.eval_C,
    hv0, hv1, hv2]
  have hgeom : (1 + x ^ (n + 1)) * ∑ j ∈ Finset.range (n - 1), (-(x ^ (n + 1))) ^ j =
      1 - (-(x ^ (n + 1))) ^ (n - 1) := by
    have hg := geom_sum_mul (-(x ^ (n + 1))) (n - 1)
    linear_combination -hg
  have hC : x + x ^ (n + 2) = x * (1 + x ^ (n + 1)) := by
    rw [pow_succ']
    ring
  have hexp : (n + 1) * (n - 1) + 1 = n * n := by
    cases n with
    | zero => omega
    | succ k =>
      simp only [Nat.succ_sub_one]
      ring
  have hpow : x * (x ^ (n + 1)) ^ (n - 1) = (x ^ n) ^ n := by
    rw [← pow_mul, ← pow_succ', hexp, pow_mul]
  have hnegpow : (-(x ^ (n + 1))) ^ (n - 1) = (-1 : ℤ) ^ (n - 1) * (x ^ (n + 1)) ^ (n - 1) := by
    rw [neg_eq_neg_one_mul, mul_pow]
  calc x = x * (1 - (-(x ^ (n + 1))) ^ (n - 1)) + (-1 : ℤ) ^ (n - 1) * (x * (x ^ (n + 1)) ^ (n - 1)) := by
          rw [hnegpow]; ring
    _ = x * ((1 + x ^ (n + 1)) * ∑ j ∈ Finset.range (n - 1), (-(x ^ (n + 1))) ^ j) +
          (-1 : ℤ) ^ (n - 1) * (x ^ n) ^ n := by rw [hgeom, hpow]
    _ = (x + x ^ (n + 2)) * ∑ j ∈ Finset.range (n - 1), (-(x ^ (n + 1))) ^ j +
          (-1 : ℤ) ^ (n - 1) * (x ^ n) ^ n := by rw [hC]; ring

end Thsis.Unit92
