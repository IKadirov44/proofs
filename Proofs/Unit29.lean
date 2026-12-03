import Statements.PutnamBench.Putnam1965B2

open EuclideanGeometry Topology Filter Complex
open PutnamBench

namespace Thsis.Unit29

/-- Unit 29: PutnamBench.putnam_1965_b2 (Putnam 1965 B2). Prove exactly this statement; do not change it. -/
theorem proof (n : ℕ)
(hn : n > 1)
(won : Fin n → Fin n → Bool)
(hirrefl : ∀ i : Fin n, won i i = false)
(hantisymm : ∀ i j : Fin n, i ≠ j → won i j = ¬won j i)
(w l : Fin n → ℤ)
(hw : w = fun r : Fin n => ∑ j : Fin n, (if won r j then 1 else 0))
(hl : l = fun r : Fin n => n - 1 - w r)
: ∑ r : Fin n, (w r)^2 = ∑ r : Fin n, (l r)^2 := by
  have hsum_w : 2 * ∑ r : Fin n, w r = (n : ℤ) * ((n : ℤ) - 1) := by
    rw [hw]
    have hswap : ∑ r : Fin n, ∑ j : Fin n, (if won r j = true then (1 : ℤ) else 0) =
        ∑ r : Fin n, ∑ j : Fin n, (if won j r = true then (1 : ℤ) else 0) :=
      Finset.sum_comm
    have hadd : (∑ r : Fin n, ∑ j : Fin n, (if won r j = true then (1 : ℤ) else 0)) +
        (∑ r : Fin n, ∑ j : Fin n, (if won j r = true then (1 : ℤ) else 0)) =
        ∑ r : Fin n, ∑ j : Fin n, (if r = j then (0 : ℤ) else 1) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro r _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hrj : r = j
      · subst hrj
        simp [hirrefl]
      · have hanti := hantisymm r j hrj
        cases h1 : won r j <;> cases h2 : won j r <;> simp_all
    have hdiag : ∀ r : Fin n, ∑ j : Fin n, (if r = j then (0 : ℤ) else 1) = (n : ℤ) - 1 := by
      intro r
      have hsplit : ∑ j : Fin n, (if r = j then (0 : ℤ) else 1) +
          ∑ j : Fin n, (if r = j then (1 : ℤ) else 0) = ∑ _j : Fin n, (1 : ℤ) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        split_ifs <;> ring
      have h1 : ∑ j : Fin n, (if r = j then (1 : ℤ) else 0) = 1 := by simp
      have h2 : ∑ _j : Fin n, (1 : ℤ) = (n : ℤ) := by simp
      linarith
    have htot : ∑ r : Fin n, ∑ j : Fin n, (if r = j then (0 : ℤ) else 1) = (n : ℤ) * ((n : ℤ) - 1) := by
      simp_rw [hdiag]
      simp
      ring
    linarith
  have hexpand : ∑ r : Fin n, (l r) ^ 2 =
      ∑ r : Fin n, ((n : ℤ) - 1) ^ 2 - 2 * ((n : ℤ) - 1) * (∑ r : Fin n, w r) + ∑ r : Fin n, (w r) ^ 2 := by
    have hterm : ∀ r : Fin n, (l r) ^ 2 = ((n : ℤ) - 1) ^ 2 - 2 * ((n : ℤ) - 1) * w r + (w r) ^ 2 := by
      intro r
      rw [hl]
      dsimp only
      ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hconst : ∑ _r : Fin n, ((n : ℤ) - 1) ^ 2 = (n : ℤ) * ((n : ℤ) - 1) ^ 2 := by simp
  rw [hexpand, hconst]
  nlinarith

end Thsis.Unit29

