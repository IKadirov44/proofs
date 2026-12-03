import Statements.PutnamBench.Putnam1974B3

open Set Nat Polynomial Filter Topology
open PutnamBench

namespace Thsis.Unit102

private def d : ℕ → ℤ
  | 0 => 2
  | 1 => 2
  | n + 2 => 2 * d (n + 1) - 9 * d n

/-- Unit 102: PutnamBench.putnam_1974_b3 (Putnam 1974 B3). Prove exactly this statement; do not change it. -/
theorem proof (α : ℝ)
(ha : Real.cos (Real.pi * α) = (1 : ℝ)/3)
: Irrational α := by
  have hd_cos : ∀ n : ℕ, (d n : ℝ) = 3 ^ n * (2 * Real.cos (n * (Real.pi * α))) := by
    intro n
    induction n using Nat.twoStepInduction with
    | zero => simp [d]
    | one =>
      simp only [d, Int.cast_ofNat, pow_one, Nat.cast_one, one_mul, ha]
      norm_num
    | more k ih0 ih1 =>
      have hd_rec : d (k + 2) = 2 * d (k + 1) - 9 * d k := rfl
      rw [hd_rec]
      push_cast
      rw [ih0, ih1]
      have hcos_add : Real.cos (((k + 2 : ℕ) : ℝ) * (Real.pi * α)) +
          Real.cos ((k : ℕ) * (Real.pi * α)) =
          2 * Real.cos (((k + 1 : ℕ) : ℝ) * (Real.pi * α)) * Real.cos (Real.pi * α) := by
        have h1 : ((k + 2 : ℕ) : ℝ) * (Real.pi * α) =
            ((k + 1 : ℕ) : ℝ) * (Real.pi * α) + Real.pi * α := by push_cast; ring
        have h2 : (k : ℝ) * (Real.pi * α) =
            ((k + 1 : ℕ) : ℝ) * (Real.pi * α) - Real.pi * α := by push_cast; ring
        rw [h1, h2, Real.cos_add, Real.cos_sub]
        ring
      rw [ha] at hcos_add
      have hcos_eq : Real.cos (((k : ℝ) + 2) * (Real.pi * α)) =
          2 / 3 * Real.cos (((k : ℝ) + 1) * (Real.pi * α)) -
          Real.cos ((k : ℝ) * (Real.pi * α)) := by
        push_cast at hcos_add
        linarith
      rw [hcos_eq, show (3 : ℝ) ^ (k + 2) = 9 * 3 ^ k by ring,
          show (3 : ℝ) ^ (k + 1) = 3 * 3 ^ k by ring]
      push_cast
      ring
  have hd_mod3 : ∀ n : ℕ, d n % 3 = 1 ∨ d n % 3 = 2 := by
    intro n
    induction n using Nat.twoStepInduction with
    | zero => decide
    | one => decide
    | more k _ ih1 =>
      have hd_rec : d (k + 2) = 2 * d (k + 1) - 9 * d k := rfl
      rw [hd_rec]
      omega
  rintro ⟨r, rfl⟩
  let q : ℕ := r.den
  have hq : 0 < q := r.pos
  have hcos_q : Real.cos ((q : ℝ) * (Real.pi * (r : ℝ))) = (-1 : ℝ) ^ r.num := by
    have hr_rat : (q : ℚ) * r = (r.num : ℚ) := by
      dsimp only [q]
      rw [mul_comm]
      exact Rat.mul_den_eq_num r
    have hr : (q : ℝ) * (r : ℝ) = (r.num : ℝ) := by exact_mod_cast hr_rat
    rw [show (q : ℝ) * (Real.pi * (r : ℝ)) = ((q : ℝ) * (r : ℝ)) * Real.pi by ring, hr]
    exact Real.cos_int_mul_pi r.num
  have hd_q : (d q : ℝ) = (3 : ℝ) ^ q * (2 * (-1 : ℝ) ^ r.num) := by
    rw [hd_cos q, hcos_q]
  have hpm : (-1 : ℝ) ^ r.num = 1 ∨ (-1 : ℝ) ^ r.num = -1 := by
    have hsq : ((-1 : ℝ) ^ r.num) ^ 2 = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]
      norm_num
    exact sq_eq_one_iff.mp hsq
  have h3_dvd : (3 : ℤ) ∣ d q := by
    rcases hpm with h | h
    · have hd_int : (d q : ℝ) = (((2 * (3 : ℤ) ^ q : ℤ)) : ℝ) := by
        rw [hd_q, h]
        push_cast
        ring
      have hd_eq : d q = 2 * (3 : ℤ) ^ q := Int.cast_injective hd_int
      rw [hd_eq]
      exact dvd_mul_of_dvd_right (dvd_pow_self 3 hq.ne') 2
    · have hd_int : (d q : ℝ) = (((-2 * (3 : ℤ) ^ q : ℤ)) : ℝ) := by
        rw [hd_q, h]
        push_cast
        ring
      have hd_eq : d q = -2 * (3 : ℤ) ^ q := Int.cast_injective hd_int
      rw [hd_eq]
      exact dvd_mul_of_dvd_right (dvd_pow_self 3 hq.ne') (-2)
  have hmod0 : d q % 3 = 0 := Int.emod_eq_zero_of_dvd h3_dvd
  rcases hd_mod3 q with h1 | h2 <;> omega

end Thsis.Unit102

