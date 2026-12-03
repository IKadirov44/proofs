import Statements.PutnamBench.Putnam1993A2

open PutnamBench

namespace Thsis.Unit166

/-- Unit 166: PutnamBench.putnam_1993_a2 (Putnam 1993 A2). Prove exactly this statement; do not change it. -/
theorem proof (x : ℕ → ℝ)
(xnonzero : ∀ n : ℕ, x n ≠ 0)
(hx : ∀ n ≥ 1, (x n) ^ 2 - x (n - 1) * x (n + 1) = 1)
: ∃ a : ℝ, ∀ n ≥ 1, x (n + 1) = a * x n - x (n - 1) := by
  let a : ℝ := (x 0 + x 2) / x 1
  refine ⟨a, ?_⟩
  have h_ratio : ∀ n ≥ 1, (x (n - 1) + x (n + 1)) / x n = a := by
    intro n hn
    induction n with
    | zero => omega
    | succ k ih =>
      rcases eq_or_lt_of_le hn with hk1 | hk1
      · have hk0 : k = 0 := by omega
        subst hk0
        rfl
      · have hk_ge1 : 1 ≤ k := by omega
        have ih' := ih hk_ge1
        have h1 := hx k hk_ge1
        have h2 := hx (k + 1) (by omega)
        simp only [Nat.add_sub_cancel] at h2 ⊢
        have h_cross : (x (k - 1) + x (k + 1)) * x (k + 1) = (x k + x (k + 2)) * x k := by
          linarith [h1, h2]
        have hxk : x k ≠ 0 := xnonzero k
        have hxk1 : x (k + 1) ≠ 0 := xnonzero (k + 1)
        rw [← ih']
        field_simp [hxk, hxk1]
        linarith [h_cross]
  intro n hn
  have hr := h_ratio n hn
  have hxn : x n ≠ 0 := xnonzero n
  have hmul : x (n - 1) + x (n + 1) = a * x n := by
    rw [← hr]
    field_simp [hxn]
  linarith

end Thsis.Unit166
