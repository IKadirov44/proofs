import Statements.PutnamBench.Putnam1962B1

open PutnamBench

namespace Thsis.Unit5

/-- Unit 5: PutnamBench.putnam_1962_b1 (Putnam 1962 B1). Prove exactly this statement; do not change it. -/
theorem proof (p : ℕ → ℝ → ℝ)
(x y : ℝ)
(n : ℕ)
(h0 : p 0 = fun x : ℝ => 1)
(hp : ∀ n > 0, p n = fun x : ℝ => ∏ i ∈ Finset.range n, (x - i))
: p n (x+y) = ∑ k ∈ Finset.range (n+1), Nat.choose n k * (p k x) * (p (n - k) y) := by
  have hp_all : ∀ m z, p m z = ∏ i ∈ Finset.range m, (z - (i : ℝ)) := by
    intro m z
    cases m with
    | zero => rw [h0]; simp
    | succ m => rw [hp (m + 1) (Nat.succ_pos m)]
  have hp_succ : ∀ m z, p (m + 1) z = p m z * (z - (m : ℝ)) := by
    intro m z
    rw [hp_all, hp_all, Finset.prod_range_succ]
  induction n with
  | zero =>
    simp [hp_all]
  | succ n ih =>
    rw [hp_succ, ih, Finset.sum_mul]
    have hsplit : ∀ k ∈ Finset.range (n + 1),
        (Nat.choose n k : ℝ) * p k x * p (n - k) y * (x + y - (n : ℝ)) =
        (Nat.choose n k : ℝ) * p (k + 1) x * p (n - k) y +
        (Nat.choose n k : ℝ) * p k x * p (n + 1 - k) y := by
      intro k hk
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hsub : n + 1 - k = (n - k) + 1 := by omega
      rw [hp_succ k x, hsub, hp_succ (n - k) y]
      have hcast : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub hkn
      rw [hcast]
      ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    -- Reindex and combine using Pascal's identity
    rw [Finset.sum_range_succ' (f := fun k => (Nat.choose (n + 1) k : ℝ) * p k x * p (n + 1 - k) y)]
    rw [Finset.sum_range_succ' (f := fun k => (Nat.choose n k : ℝ) * p k x * p (n + 1 - k) y)]
    rw [Finset.sum_range_succ (f := fun k => (Nat.choose n k : ℝ) * p (k + 1) x * p (n - k) y)]
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.sub_zero, Nat.sub_self,
      Nat.succ_sub_succ_eq_sub, Nat.cast_one, one_mul]
    -- Now combine the two middle sums over `Finset.range n`
    have hmid :
        (∑ k ∈ Finset.range n, (Nat.choose n k : ℝ) * p (k + 1) x * p (n - k) y) +
        (∑ k ∈ Finset.range n, (Nat.choose n (k + 1) : ℝ) * p (k + 1) x * p (n - k) y) =
        ∑ k ∈ Finset.range n, (Nat.choose (n + 1) (k + 1) : ℝ) * p (k + 1) x * p (n - k) y := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Nat.choose_succ_succ, Nat.cast_add]
      ring
    have hlast :
        (∑ k ∈ Finset.range (n + 1),
          (Nat.choose (n + 1) (k + 1) : ℝ) * p (k + 1) x * p (n - k) y) =
        (∑ k ∈ Finset.range n,
          (Nat.choose (n + 1) (k + 1) : ℝ) * p (k + 1) x * p (n - k) y) +
        p (n + 1) x * p 0 y := by
      rw [Finset.sum_range_succ]
      simp
    rw [hlast, ← hmid]
    ring

end Thsis.Unit5
