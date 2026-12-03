import Statements.PutnamBench.Putnam1994A4

open Filter Topology
open PutnamBench

namespace Thsis.Unit176

/-- Unit 176: PutnamBench.putnam_1994_a4 (Putnam 1994 A4). Prove exactly this statement; do not change it. -/
theorem proof (A B : Matrix (Fin 2) (Fin 2) ℤ)
  (ABinv : Nonempty (Invertible A) ∧
    Nonempty (Invertible (A + B)) ∧
    Nonempty (Invertible (A + 2 * B)) ∧
    Nonempty (Invertible (A + 3 * B)) ∧
    Nonempty (Invertible (A + 4 * B)))
  : Nonempty (Invertible (A + 5 * B)) := by
  have hdet_inv : ∀ M : Matrix (Fin 2) (Fin 2) ℤ, Nonempty (Invertible M) → M.det = 1 ∨ M.det = -1 := by
    intro M ⟨hM⟩
    exact Int.isUnit_iff.mp (Matrix.isUnit_det_of_invertible M)
  have h0 := hdet_inv A ABinv.1
  have h1 := hdet_inv (A + B) ABinv.2.1
  have h2 := hdet_inv (A + 2 * B) ABinv.2.2.1
  have h3 := hdet_inv (A + 3 * B) ABinv.2.2.2.1
  have h4 := hdet_inv (A + 4 * B) ABinv.2.2.2.2
  obtain ⟨a, b, c, hd0, hd1, hd2, hd3, hd4, hd5⟩ :
      ∃ a b c : ℤ,
        A.det = c ∧
        (A + B).det = a + b + c ∧
        (A + 2 * B).det = 4 * a + 2 * b + c ∧
        (A + 3 * B).det = 9 * a + 3 * b + c ∧
        (A + 4 * B).det = 16 * a + 4 * b + c ∧
        (A + 5 * B).det = 25 * a + 5 * b + c := by
    refine ⟨B 0 0 * B 1 1 - B 0 1 * B 1 0,
      A 0 0 * B 1 1 + B 0 0 * A 1 1 - A 0 1 * B 1 0 - B 0 1 * A 1 0,
      A 0 0 * A 1 1 - A 0 1 * A 1 0, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [Matrix.det_fin_two]
    · simp [Matrix.det_fin_two]; ring
    · simp [Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.ofNat_apply]; ring
    · simp [Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.ofNat_apply]; ring
    · simp [Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.ofNat_apply]; ring
    · simp [Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.ofNat_apply]; ring
  rw [hd0] at h0
  rw [hd1] at h1
  rw [hd2] at h2
  rw [hd3] at h3
  rw [hd4] at h4
  have h5 : (A + 5 * B).det = 1 ∨ (A + 5 * B).det = -1 := by
    rw [hd5]
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
      rcases h3 with h3 | h3 <;> rcases h4 with h4 | h4 <;> omega
  have hunit : IsUnit (A + 5 * B).det := Int.isUnit_iff.mpr h5
  exact ⟨Matrix.invertibleOfIsUnitDet (A + 5 * B) hunit⟩

end Thsis.Unit176
