import Statements.PutnamBench.Putnam1964A4

open Set Function
open PutnamBench

namespace Thsis.Unit17

/-- Unit 17: PutnamBench.putnam_1964_a4 (Putnam 1964 A4). Prove exactly this statement; do not change it. -/
theorem proof (u : ℕ → ℤ)
(boundedu : ∃ B T : ℤ, ∀ n : ℕ, B ≤ u n ∧ u n ≤ T)
(hu : ∀ n ≥ 4, u n = ((u (n - 1) + u (n - 2) + u (n - 3) * u (n - 4)) : ℝ) / (u (n - 1) * u (n - 2) + u (n - 3) + u (n - 4)) ∧ (u (n - 1) * u (n - 2) + u (n - 3) + u (n - 4)) ≠ 0)
: (∃ N c : ℕ, c > 0 ∧ ∀ n ≥ N, u (n + c) = u n) := by
  rcases boundedu with ⟨B, T, hBT⟩
  let S : Set ℤ := Set.Icc B T
  have hSfin : S.Finite := Set.finite_Icc B T
  haveI : Finite S := hSfin.to_subtype
  let v : ℕ → S × S × S × S := fun n =>
    (⟨u n, hBT n⟩, ⟨u (n + 1), hBT (n + 1)⟩, ⟨u (n + 2), hBT (n + 2)⟩, ⟨u (n + 3), hBT (n + 3)⟩)
  obtain ⟨i, j, hij, hvij⟩ := Finite.exists_ne_map_eq_of_infinite v
  have hlt : ∃ N c : ℕ, c > 0 ∧ v N = v (N + c) := by
    rcases lt_or_gt_of_ne hij with h | h
    · refine ⟨i, j - i, by omega, ?_⟩
      simpa [show i + (j - i) = j by omega] using hvij
    · refine ⟨j, i - j, by omega, ?_⟩
      simpa [show j + (i - j) = i by omega] using hvij.symm
  rcases hlt with ⟨N, c, hc, hv⟩
  have h0 : u (N + c) = u N := congrArg (fun x => x.1.1) hv.symm
  have h1 : u (N + c + 1) = u (N + 1) := congrArg (fun x => x.2.1.1) hv.symm
  have h2 : u (N + c + 2) = u (N + 2) := congrArg (fun x => x.2.2.1.1) hv.symm
  have h3 : u (N + c + 3) = u (N + 3) := congrArg (fun x => x.2.2.2.1) hv.symm
  have hall : ∀ m : ℕ, u (N + c + m) = u (N + m) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      match m with
      | 0 => simpa using h0
      | 1 => simpa using h1
      | 2 => simpa using h2
      | 3 => simpa using h3
      | k + 4 =>
        have hstep1 := (hu (N + c + (k + 4)) (by omega)).1
        have hstep2 := (hu (N + (k + 4)) (by omega)).1
        have hm1 : u (N + c + (k + 4) - 1) = u (N + (k + 4) - 1) := by
          have := ih (k + 3) (by omega)
          simpa [show N + c + (k + 4) - 1 = N + c + (k + 3) by omega,
                 show N + (k + 4) - 1 = N + (k + 3) by omega] using this
        have hm2 : u (N + c + (k + 4) - 2) = u (N + (k + 4) - 2) := by
          have := ih (k + 2) (by omega)
          simpa [show N + c + (k + 4) - 2 = N + c + (k + 2) by omega,
                 show N + (k + 4) - 2 = N + (k + 2) by omega] using this
        have hm3 : u (N + c + (k + 4) - 3) = u (N + (k + 4) - 3) := by
          have := ih (k + 1) (by omega)
          simpa [show N + c + (k + 4) - 3 = N + c + (k + 1) by omega,
                 show N + (k + 4) - 3 = N + (k + 1) by omega] using this
        have hm4 : u (N + c + (k + 4) - 4) = u (N + (k + 4) - 4) := by
          have := ih k (by omega)
          simpa [show N + c + (k + 4) - 4 = N + c + k by omega,
                 show N + (k + 4) - 4 = N + k by omega] using this
        have hreal : (u (N + c + (k + 4)) : ℝ) = (u (N + (k + 4)) : ℝ) := by
          rw [hstep1, hstep2, hm1, hm2, hm3, hm4]
        exact Int.cast_injective hreal
  refine ⟨N, c, hc, fun n hn => ?_⟩
  have := hall (n - N)
  simpa [show N + c + (n - N) = n + c by omega, show N + (n - N) = n by omega] using this

end Thsis.Unit17

