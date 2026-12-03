import Statements.PutnamBench.Putnam1983B4

open Nat Real
open PutnamBench

namespace Thsis.Unit138

private lemma floor_sqrt_eq_nat_sqrt (m : ℕ) :
    Int.floor (Real.sqrt (m : ℝ)) = (Nat.sqrt m : ℤ) := by
  rw [Int.floor_eq_iff]
  have h1 : (Nat.sqrt m) ^ 2 ≤ m := Nat.sqrt_le' m
  have h2 : m < (Nat.sqrt m + 1) ^ 2 := Nat.lt_succ_sqrt' m
  have h1r : ((Nat.sqrt m : ℤ) : ℝ) ^ 2 ≤ (m : ℝ) := by exact_mod_cast h1
  have h2r : (m : ℝ) < (((Nat.sqrt m : ℤ) : ℝ) + 1) ^ 2 := by exact_mod_cast h2
  constructor
  · exact Real.le_sqrt_of_sq_le h1r
  · rw [Real.sqrt_lt' (by positivity)]
    exact h2r

private lemma nat_sqrt_eq (m k : ℕ) (h1 : k ^ 2 ≤ m) (h2 : m < (k + 1) ^ 2) :
    Nat.sqrt m = k := by
  have hle : k ≤ Nat.sqrt m := Nat.le_sqrt'.mpr h1
  have hlt : Nat.sqrt m < k + 1 := Nat.sqrt_lt'.mpr h2
  omega

/-- Unit 138: PutnamBench.putnam_1983_b4 (Putnam 1983 B4). Prove exactly this statement; do not change it. -/
theorem proof (f : ℕ → ℤ)
    (a : ℕ → ℕ)
    (hf : f = fun (n : ℕ) ↦ n + Int.floor (√n))
    (ha0 : a 0 > 0)
    (han : ∀ n : ℕ, a (n + 1) = f (a n)) :
    (∃ i : ℕ, ∃ s : ℤ, a i = s ^ 2) := by
  have hstep : ∀ n : ℕ, a (n + 1) = a n + Nat.sqrt (a n) := by
    intro n
    have h := han n
    rw [hf] at h
    dsimp only at h
    rw [floor_sqrt_eq_nat_sqrt] at h
    exact_mod_cast h
  have hrec : ∀ r : ℕ, ∀ n : ℕ, a n - (Nat.sqrt (a n)) ^ 2 = r →
      ∃ i : ℕ, ∃ s : ℤ, a i = s ^ 2 := by
    intro r
    induction r using Nat.strong_induction_on with
    | _ r ih =>
      intro n hr
      set k := Nat.sqrt (a n)
      have hk_le : k ^ 2 ≤ a n := Nat.sqrt_le' (a n)
      have hk_lt : a n < (k + 1) ^ 2 := Nat.lt_succ_sqrt' (a n)
      have han_eq : a n = k ^ 2 + r := by omega
      have hsq_exp : (k + 1) ^ 2 = k ^ 2 + 2 * k + 1 := by ring
      rcases eq_or_lt_of_le (Nat.zero_le r) with rfl | hr_pos
      · refine ⟨n, (k : ℤ), ?_⟩
        exact_mod_cast (by omega : a n = k ^ 2)
      · by_cases hr_le : r ≤ k
        · have h1 : a (n + 1) = k ^ 2 + r + k := by rw [hstep n]; omega
          have hsqrt1 : Nat.sqrt (a (n + 1)) = k :=
            nat_sqrt_eq (a (n + 1)) k (by nlinarith) (by nlinarith)
          have h2 : a (n + 2) = (k + 1) ^ 2 + (r - 1) := by
            rw [hstep (n + 1), hsqrt1, h1, hsq_exp]
            omega
          have hsqrt2 : Nat.sqrt (a (n + 2)) = k + 1 :=
            nat_sqrt_eq (a (n + 2)) (k + 1) (by omega) (by
              rw [h2]
              have : (k + 1 + 1) ^ 2 = (k + 1) ^ 2 + 2 * (k + 1) + 1 := by ring
              omega)
          have hr2 : a (n + 2) - (Nat.sqrt (a (n + 2))) ^ 2 = r - 1 := by
            rw [hsqrt2, h2]
            omega
          exact ih (r - 1) (by omega) (n + 2) hr2
        · have hk_def : Nat.sqrt (a n) = k := rfl
          have hr_ub : r ≤ 2 * k := by omega
          have h1 : a (n + 1) = (k + 1) ^ 2 + (r - k - 1) := by
            rw [hstep n, hk_def, hsq_exp]
            omega
          have hsqrt1 : Nat.sqrt (a (n + 1)) = k + 1 :=
            nat_sqrt_eq (a (n + 1)) (k + 1) (by omega) (by
              rw [h1]
              have : (k + 1 + 1) ^ 2 = (k + 1) ^ 2 + 2 * (k + 1) + 1 := by ring
              omega)
          have hr1 : a (n + 1) - (Nat.sqrt (a (n + 1))) ^ 2 = r - k - 1 := by
            rw [hsqrt1, h1]
            omega
          exact ih (r - k - 1) (by omega) (n + 1) hr1
  exact hrec (a 0 - (Nat.sqrt (a 0)) ^ 2) 0 rfl

end Thsis.Unit138
