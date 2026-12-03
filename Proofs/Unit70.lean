import Statements.PutnamBench.Putnam1969B6

open Matrix Filter Topology Set Nat
open PutnamBench

namespace Thsis.Unit70

/-- Unit 70: PutnamBench.putnam_1969_b6 (Putnam 1969 B6). Prove exactly this statement; do not change it. -/
theorem proof (A : Matrix (Fin 3) (Fin 2) ℝ)
(B : Matrix (Fin 2) (Fin 3) ℝ)
(p : Fin 3 → Fin 3 → ℝ)
(hp : p 0 0 = 8 ∧ p 0 1 = 2 ∧ p 0 2 = -2 ∧
p 1 0 = 2 ∧ p 1 1 = 5 ∧ p 1 2 = 4 ∧
p 2 0 = -2 ∧ p 2 1 = 4 ∧ p 2 2 = 5)
(hAB : A * B = Matrix.of p)
: B * A = 9 * (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have hp2 : Matrix.of p * Matrix.of p = (9 : ℝ) • Matrix.of p := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, hp.1, hp.2.1, hp.2.2.1,
        hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1,
        hp.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2] <;>
      norm_num
  let M : Matrix (Fin 2) (Fin 2) ℝ := B * A - (9 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hAMB : A * M * B = 0 := by
    calc A * M * B = A * (B * A - (9 : ℝ) • 1) * B := rfl
      _ = (A * B) * (A * B) - (9 : ℝ) • (A * B) := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.mul_one, Matrix.mul_assoc]
      _ = 0 := by rw [hAB, hp2, sub_self]
  let A2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of (fun i j => A i.castSucc j)
  let B2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of (fun i j => B i j.castSucc)
  have hA2B2 : A2 * B2 = Matrix.of (fun i j => p i.castSucc j.castSucc) := by
    ext i j
    have h := congr_fun (congr_fun hAB i.castSucc) j.castSucc
    simpa [A2, B2, Matrix.mul_apply, Fin.sum_univ_two] using h
  have hdet : A2.det * B2.det = 36 := by
    rw [← Matrix.det_mul, hA2B2, Matrix.det_fin_two]
    simp [hp.1, hp.2.1, hp.2.2.2.1, hp.2.2.2.2.1]
    norm_num
  have hA2_det : IsUnit A2.det := isUnit_iff_ne_zero.mpr (by intro h; rw [h, zero_mul] at hdet; norm_num at hdet)
  have hB2_det : IsUnit B2.det := isUnit_iff_ne_zero.mpr (by intro h; rw [h, mul_zero] at hdet; norm_num at hdet)
  have hA2MB2 : A2 * M * B2 = 0 := by
    ext i j
    have h0 := congr_fun (congr_fun hAMB i.castSucc) j.castSucc
    simpa [A2, B2, Matrix.mul_apply, Fin.sum_univ_two] using h0
  have hM : M = 0 := by
    calc M = (A2⁻¹ * A2) * M * (B2 * B2⁻¹) := by
          rw [Matrix.nonsing_inv_mul _ hA2_det, Matrix.mul_nonsing_inv _ hB2_det, Matrix.one_mul, Matrix.mul_one]
      _ = A2⁻¹ * (A2 * M * B2) * B2⁻¹ := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hA2MB2, Matrix.mul_zero, Matrix.zero_mul]
  have hBA : B * A = (9 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := sub_eq_zero.mp hM
  rw [hBA, mul_one, show (9 : Matrix (Fin 2) (Fin 2) ℝ) = 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by norm_num]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> norm_num

end Thsis.Unit70
