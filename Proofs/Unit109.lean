import Statements.PutnamBench.Putnam1976A2

open MvPolynomial
open PutnamBench

namespace Thsis.Unit109

/-- Unit 109: PutnamBench.putnam_1976_a2 (Putnam 1976 A2). Prove exactly this statement; do not change it. -/
theorem proof (P Q : MvPolynomial (Fin 2) ℤ)
    (hP : P = X 0 ^ 2 * X 1 + X 0 * X 1 ^ 2)
    (hQ : Q = X 0 ^ 2 + X 0 * X 1 + X 1 ^ 2)
    (F G : ℕ → MvPolynomial (Fin 2) ℤ)
    (hF : ∀ n, F n = (X 0 + X 1) ^ n - X 0 ^ n - X 1 ^ n)
    (hG : ∀ n, G n = (X 0 + X 1) ^ n + X 0 ^ n + X 1 ^ n)
    (n : ℕ)
    (hn : 0 < n) :
    ∃ A : MvPolynomial (Fin 2) ℤ,
      F n = aeval ![P, Q] A ∨
      G n = aeval ![P, Q] A := by
  let S : ℕ → MvPolynomial (Fin 2) ℤ := fun k => (X 0 + X 1) ^ k + (-X 0) ^ k + (-X 1) ^ k
  have h_cubic : ∀ t : MvPolynomial (Fin 2) ℤ,
      t = X 0 + X 1 ∨ t = -X 0 ∨ t = -X 1 → t ^ 3 = Q * t + P := by
    rintro t (rfl | rfl | rfl) <;> rw [hP, hQ] <;> ring
  have h_rec : ∀ k : ℕ, S (k + 3) = Q * S (k + 1) + P * S k := by
    intro k
    have h1 := congrArg (· * (X 0 + X 1) ^ k) (h_cubic (X 0 + X 1) (Or.inl rfl))
    have h2 := congrArg (· * (-X 0) ^ k) (h_cubic (-X 0) (Or.inr (Or.inl rfl)))
    have h3 := congrArg (· * (-X 1) ^ k) (h_cubic (-X 1) (Or.inr (Or.inr rfl)))
    dsimp [S]
    linear_combination h1 + h2 + h3
  have h_S : ∀ k : ℕ, ∃ A : MvPolynomial (Fin 2) ℤ, S k = aeval ![P, Q] A := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      rcases k with _ | _ | _ | k
      · refine ⟨3, ?_⟩
        simp only [S, pow_zero, map_ofNat]
        ring
      · refine ⟨0, ?_⟩
        simp [S]
      · refine ⟨2 * X 1, ?_⟩
        simp only [S, hQ, map_mul, map_ofNat, aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero]
        ring
      · obtain ⟨A1, hA1⟩ := ih (k + 1) (by omega)
        obtain ⟨A0, hA0⟩ := ih k (by omega)
        refine ⟨X 1 * A1 + X 0 * A0, ?_⟩
        rw [h_rec k, hA1, hA0]
        simp
  obtain ⟨A, hA⟩ := h_S n
  refine ⟨A, ?_⟩
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · right
    rw [hG, ← hA]
    dsimp [S]
    simp only [show m + m = 2 * m by ring, pow_mul, neg_sq]
  · left
    rw [hF, ← hA]
    dsimp [S]
    have h_neg : ∀ x : MvPolynomial (Fin 2) ℤ, (-x) ^ (2 * m + 1) = -x ^ (2 * m + 1) :=
      fun x => Odd.neg_pow ⟨m, rfl⟩ x
    rw [h_neg (X 0), h_neg (X 1)]
    ring

end Thsis.Unit109

