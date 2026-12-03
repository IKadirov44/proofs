import Statements.PutnamBench.Putnam1986B6

open  Real Equiv Polynomial Filter Topology MvPolynomial Matrix
open PutnamBench

namespace Thsis.Unit144

/-- Unit 144: PutnamBench.putnam_1986_b6 (Putnam 1986 B6). Prove exactly this statement; do not change it. -/
theorem proof (n : ℕ)
(npos : n > 0)
(F : Type*) [Field F]
(A B C D : Matrix (Fin n) (Fin n) F)
(hsymm : IsSymm (A * Bᵀ) ∧ IsSymm (C * Dᵀ))
(hid : A * Dᵀ - B * Cᵀ = 1)
: (Aᵀ * D - Cᵀ * B = 1) := by
  have hAB : B * Aᵀ = A * Bᵀ := by
    have h := hsymm.1.eq
    simpa [Matrix.transpose_mul, Matrix.transpose_transpose] using h
  have hCD : D * Cᵀ = C * Dᵀ := by
    have h := hsymm.2.eq
    simpa [Matrix.transpose_mul, Matrix.transpose_transpose] using h
  have hDA : D * Aᵀ - C * Bᵀ = 1 := by
    have h := congr_arg Matrix.transpose hid
    simpa [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_one] using h
  let M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F := Matrix.fromBlocks A B C D
  let N : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F := Matrix.fromBlocks Dᵀ (-Bᵀ) (-Cᵀ) Aᵀ
  have hMN : M * N = 1 := by
    dsimp only [M, N]
    rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
    congr 1
    · simpa [sub_eq_add_neg, Matrix.mul_neg] using hid
    · simp [hAB]
    · simp [hCD]
    · calc C * (-Bᵀ) + D * Aᵀ = D * Aᵀ - C * Bᵀ := by simp [sub_eq_add_neg, add_comm]
        _ = 1 := hDA
  have hNM : N * M = 1 := mul_eq_one_comm.mp hMN
  ext i j
  have hij := congr_fun (congr_fun hNM (Sum.inr i)) (Sum.inr j)
  dsimp only [M, N] at hij
  rw [Matrix.fromBlocks_multiply] at hij
  simpa [Matrix.neg_mul, sub_eq_add_neg, add_comm, Matrix.one_apply] using hij

end Thsis.Unit144

