import Statements.PutnamBench.Putnam1972A1

open EuclideanGeometry Filter Topology Set
open PutnamBench

namespace Thsis.Unit86

/-- Unit 86: PutnamBench.putnam_1972_a1 (Putnam 1972 A1). Prove exactly this statement; do not change it. -/
theorem proof (n : ℕ) (hn : n > 0)
    (fourAP : ℤ → ℤ → ℤ → ℤ → Prop)
    (hfourAP : ∀ n1 n2 n3 n4, fourAP n1 n2 n3 n4 ↔ n4-n3 = n3-n2 ∧ n3-n2 = n2-n1) :
    ¬ ∃ r : ℕ, r > 0 ∧ r + 3 ≤ n ∧ fourAP (n.choose r) (n.choose (r+1)) (n.choose (r+2)) (n.choose (r+3)) := by
  rintro ⟨r, _, hrn, h⟩
  rw [hfourAP] at h
  obtain ⟨h32, h21⟩ := h
  have hc0 : (0 : ℤ) < n.choose r := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hc1 : (0 : ℤ) < n.choose (r + 1) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hr1 : ((n.choose (r + 1) : ℤ)) * ((r : ℤ) + 1) = (n.choose r : ℤ) * ((n : ℤ) - r) := by
    have := Nat.choose_succ_right_eq n r
    zify [show r ≤ n by omega] at this
    linarith
  have hr2 : ((n.choose (r + 2) : ℤ)) * ((r : ℤ) + 2) = (n.choose (r + 1) : ℤ) * ((n : ℤ) - r - 1) := by
    have := Nat.choose_succ_right_eq n (r + 1)
    zify [show r + 1 ≤ n by omega] at this
    linarith
  have hr3 : ((n.choose (r + 3) : ℤ)) * ((r : ℤ) + 3) = (n.choose (r + 2) : ℤ) * ((n : ℤ) - r - 2) := by
    have := Nat.choose_succ_right_eq n (r + 2)
    zify [show r + 2 ≤ n by omega] at this
    linarith
  have eq1 : (n.choose r : ℤ) * (((n : ℤ) - 2 * r - 2) ^ 2 - (n + 2)) = 0 := by
    have hmul : ((r : ℤ) + 1) * ((r : ℤ) + 2) *
        ((n.choose (r + 2) : ℤ) - 2 * (n.choose (r + 1) : ℤ) + (n.choose r : ℤ)) = 0 := by
      rw [show (n.choose (r + 2) : ℤ) - 2 * (n.choose (r + 1) : ℤ) + (n.choose r : ℤ) = 0 by linarith]
      ring
    linear_combination hmul - ((r : ℤ) + 1) * hr2 - ((n : ℤ) - 3 * r - 5) * hr1
  have eq2 : (n.choose (r + 1) : ℤ) * (((n : ℤ) - 2 * r - 4) ^ 2 - (n + 2)) = 0 := by
    have hmul : ((r : ℤ) + 2) * ((r : ℤ) + 3) *
        ((n.choose (r + 3) : ℤ) - 2 * (n.choose (r + 2) : ℤ) + (n.choose (r + 1) : ℤ)) = 0 := by
      rw [show (n.choose (r + 3) : ℤ) - 2 * (n.choose (r + 2) : ℤ) + (n.choose (r + 1) : ℤ) = 0 by linarith]
      ring
    linear_combination hmul - ((r : ℤ) + 2) * hr3 - ((n : ℤ) - 3 * ((r : ℤ) + 1) - 5) * hr2
  have sq1 : ((n : ℤ) - 2 * r - 2) ^ 2 = (n : ℤ) + 2 := by
    rcases mul_eq_zero.mp eq1 with h0 | h0
    · linarith
    · linarith
  have sq2 : ((n : ℤ) - 2 * r - 4) ^ 2 = (n : ℤ) + 2 := by
    rcases mul_eq_zero.mp eq2 with h0 | h0
    · linarith
    · linarith
  nlinarith

end Thsis.Unit86

