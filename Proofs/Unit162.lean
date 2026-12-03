import Statements.PutnamBench.Putnam1992A1

open Topology Filter
open PutnamBench

namespace Thsis.Unit162

/-- Unit 162: PutnamBench.putnam_1992_a1 (Putnam 1992 A1). Prove exactly this statement; do not change it. -/
theorem proof (f : ℤ → ℤ) :
  (f = fun n ↦ 1 - n) ↔
  (∀ n : ℤ, f (f n) = n) ∧ (∀ n : ℤ, f (f (n + 2) + 2) = n) ∧ (f 0 = 1) := by
  constructor
  · rintro rfl
    exact ⟨fun n => by ring, fun n => by ring, by ring⟩
  · rintro ⟨h1, h2, h0⟩
    have h_f1 : f 1 = 0 := by
      have := h1 0
      rwa [h0] at this
    have h_step : ∀ n : ℤ, f (n + 2) = f n - 2 := by
      intro n
      have := congr_arg f (h2 n)
      rw [h1] at this
      omega
    have h_back : ∀ n : ℤ, f (n - 2) = f n + 2 := by
      intro n
      have := h_step (n - 2)
      rw [sub_add_cancel] at this
      omega
    have h_even : ∀ k : ℤ, f (2 * k) = 1 - 2 * k := by
      intro k
      induction k using Int.induction_on with
      | zero => simpa using h0
      | succ k ih =>
        rw [show 2 * ((k : ℤ) + 1) = 2 * (k : ℤ) + 2 by ring, h_step, ih]
        ring
      | pred k ih =>
        rw [show 2 * (-(k : ℤ) - 1) = 2 * -(k : ℤ) - 2 by ring, h_back, ih]
        ring
    have h_odd : ∀ k : ℤ, f (2 * k + 1) = 1 - (2 * k + 1) := by
      intro k
      induction k using Int.induction_on with
      | zero => simpa using h_f1
      | succ k ih =>
        rw [show 2 * ((k : ℤ) + 1) + 1 = (2 * (k : ℤ) + 1) + 2 by ring, h_step, ih]
        ring
      | pred k ih =>
        rw [show 2 * (-(k : ℤ) - 1) + 1 = (2 * -(k : ℤ) + 1) - 2 by ring, h_back, ih]
        ring
    ext n
    rcases Int.even_or_odd' n with ⟨k, rfl | rfl⟩
    · exact h_even k
    · exact h_odd k

end Thsis.Unit162
