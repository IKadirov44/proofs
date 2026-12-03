import Statements.PutnamBench.Putnam1971A3

open Set
open PutnamBench

namespace Thsis.Unit80

private lemma circle_chord_product_sq (u1 u2 v1 v2 w1 w2 R : ℝ) (hR : 0 < R)
    (hu : u1 ^ 2 + u2 ^ 2 = R ^ 2)
    (hv : v1 ^ 2 + v2 ^ 2 = R ^ 2)
    (hw : w1 ^ 2 + w2 ^ 2 = R ^ 2) :
    ((u1 - v1) ^ 2 + (u2 - v2) ^ 2) * ((u1 - w1) ^ 2 + (u2 - w2) ^ 2) *
      ((v1 - w1) ^ 2 + (v2 - w2) ^ 2) =
      4 * R ^ 2 * ((v1 - u1) * (w2 - u2) - (v2 - u2) * (w1 - u1)) ^ 2 := by
  let z1 : ℂ := ⟨u1, u2⟩
  let z2 : ℂ := ⟨v1, v2⟩
  let z3 : ℂ := ⟨w1, w2⟩
  have hz1 : z1 * star z1 = (R ^ 2 : ℂ) := by
    apply Complex.ext <;> simp [z1, Complex.conj_re, Complex.conj_im, ← Complex.ofReal_pow] <;>
      [nlinarith [hu]; ring]
  have hz2 : z2 * star z2 = (R ^ 2 : ℂ) := by
    apply Complex.ext <;> simp [z2, Complex.conj_re, Complex.conj_im, ← Complex.ofReal_pow] <;>
      [nlinarith [hv]; ring]
  have hz3 : z3 * star z3 = (R ^ 2 : ℂ) := by
    apply Complex.ext <;> simp [z3, Complex.conj_re, Complex.conj_im, ← Complex.ofReal_pow] <;>
      [nlinarith [hw]; ring]
  have hz1_ne : z1 ≠ 0 := fun h => by
    rw [h, zero_mul] at hz1
    exact pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hR.ne') hz1.symm
  have hz2_ne : z2 ≠ 0 := fun h => by
    rw [h, zero_mul] at hz2
    exact pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hR.ne') hz2.symm
  have hz3_ne : z3 ≠ 0 := fun h => by
    rw [h, zero_mul] at hz3
    exact pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hR.ne') hz3.symm
  have h_star1 : star z1 = (R ^ 2 : ℂ) / z1 := eq_div_of_mul_eq hz1_ne (by rw [mul_comm]; exact hz1)
  have h_star2 : star z2 = (R ^ 2 : ℂ) / z2 := eq_div_of_mul_eq hz2_ne (by rw [mul_comm]; exact hz2)
  have h_star3 : star z3 = (R ^ 2 : ℂ) / z3 := eq_div_of_mul_eq hz3_ne (by rw [mul_comm]; exact hz3)
  have h_sq_diff : ∀ a b : ℂ, (a - b) * star (a - b) =
      (((a.re - b.re) ^ 2 + (a.im - b.im) ^ 2 : ℝ) : ℂ) := by
    intro a b
    rw [show star (a - b) = starRingEnd ℂ (a - b) from rfl, Complex.mul_conj, Complex.normSq_apply]
    simp [sq]
  have h_lhs : (((u1 - v1) ^ 2 + (u2 - v2) ^ 2) * ((u1 - w1) ^ 2 + (u2 - w2) ^ 2) *
      ((v1 - w1) ^ 2 + (v2 - w2) ^ 2) : ℂ) =
      ((z1 - z2) * star (z1 - z2)) * ((z1 - z3) * star (z1 - z3)) * ((z2 - z3) * star (z2 - z3)) := by
    rw [h_sq_diff z1 z2, h_sq_diff z1 z3, h_sq_diff z2 z3]
    push_cast
    rfl
  have h_det_im : (z2 - z1) * star (z3 - z1) - star (z2 - z1) * (z3 - z1) =
      ((2 * ((v2 - u2) * (w1 - u1) - (v1 - u1) * (w2 - u2)) : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [z1, z2, z3] <;> ring
  have h_rhs : ((4 * R ^ 2 * ((v1 - u1) * (w2 - u2) - (v2 - u2) * (w1 - u1)) ^ 2 : ℝ) : ℂ) =
      -(R ^ 2 : ℂ) * ((z2 - z1) * star (z3 - z1) - star (z2 - z1) * (z3 - z1)) ^ 2 := by
    rw [h_det_im, mul_pow, Complex.I_sq]
    push_cast
    ring
  have h_complex : ((z1 - z2) * star (z1 - z2)) * ((z1 - z3) * star (z1 - z3)) * ((z2 - z3) * star (z2 - z3)) =
      -(R ^ 2 : ℂ) * ((z2 - z1) * star (z3 - z1) - star (z2 - z1) * (z3 - z1)) ^ 2 := by
    simp only [star_sub, h_star1, h_star2, h_star3]
    field_simp [hz1_ne, hz2_ne, hz3_ne]
    ring
  have h_eq := h_lhs.trans (h_complex.trans h_rhs.symm)
  exact_mod_cast h_eq

private lemma sum_sq_pos_of_ne {p q : ℝ × ℝ} (hpq : p ≠ q) :
    0 < (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 := by
  by_contra hle
  have h1 : (p.1 - q.1) ^ 2 = 0 := by linarith [sq_nonneg (p.1 - q.1), sq_nonneg (p.2 - q.2)]
  have h2 : (p.2 - q.2) ^ 2 = 0 := by linarith [sq_nonneg (p.1 - q.1), sq_nonneg (p.2 - q.2)]
  exact hpq (Prod.ext (sub_eq_zero.mp (sq_eq_zero_iff.mp h1)) (sub_eq_zero.mp (sq_eq_zero_iff.mp h2)))

/-- Unit 80: PutnamBench.putnam_1971_a3 (Putnam 1971 A3). Prove exactly this statement; do not change it. -/
theorem proof (a b c : ℝ × ℝ)
    (R : ℝ)
    (habclattice : a.1 = round a.1 ∧ a.2 = round a.2 ∧ b.1 = round b.1 ∧ b.2 = round b.2 ∧ c.1 = round c.1 ∧ c.2 = round c.2)
    (habcneq : a ≠ b ∧ a ≠ c ∧ b ≠ c)
    (hR : R > 0)
    (hcircle : ∃ C : ℝ × ℝ,
      √((a.1 - C.1)^2 + (a.2 - C.2)^2) = R ∧
      √((b.1 - C.1)^2 + (b.2 - C.2)^2) = R ∧
      √((c.1 - C.1)^2 + (c.2 - C.2)^2) = R) :
    (√((a.1 - b.1)^2 + (a.2 - b.2)^2)) * (√((a.1 - c.1)^2 + (a.2 - c.2)^2)) * (√((b.1 - c.1)^2 + (b.2 - c.2)^2)) ≥ 2 * R := by
  rcases hcircle with ⟨C, haR, hbR, hcR⟩
  have hua : (a.1 - C.1) ^ 2 + (a.2 - C.2) ^ 2 = R ^ 2 := by
    rw [← haR, Real.sq_sqrt (by positivity)]
  have hub : (b.1 - C.1) ^ 2 + (b.2 - C.2) ^ 2 = R ^ 2 := by
    rw [← hbR, Real.sq_sqrt (by positivity)]
  have huc : (c.1 - C.1) ^ 2 + (c.2 - C.2) ^ 2 = R ^ 2 := by
    rw [← hcR, Real.sq_sqrt (by positivity)]
  have hid := circle_chord_product_sq (a.1 - C.1) (a.2 - C.2) (b.1 - C.1) (b.2 - C.2)
    (c.1 - C.1) (c.2 - C.2) R hR hua hub huc
  have hid' : ((a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2) * ((a.1 - c.1) ^ 2 + (a.2 - c.2) ^ 2) *
      ((b.1 - c.1) ^ 2 + (b.2 - c.2) ^ 2) =
      4 * R ^ 2 * ((b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)) ^ 2 := by
    convert hid using 2 <;> ring
  have hab_pos : 0 < (a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2 := sum_sq_pos_of_ne habcneq.1
  have hac_pos : 0 < (a.1 - c.1) ^ 2 + (a.2 - c.2) ^ 2 := sum_sq_pos_of_ne habcneq.2.1
  have hbc_pos : 0 < (b.1 - c.1) ^ 2 + (b.2 - c.2) ^ 2 := sum_sq_pos_of_ne habcneq.2.2
  let d : ℤ := (round b.1 - round a.1) * (round c.2 - round a.2) -
    (round b.2 - round a.2) * (round c.1 - round a.1)
  have hd_cast : (d : ℝ) = (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1) := by
    simp only [d, Int.cast_sub, Int.cast_mul, ← habclattice.1, ← habclattice.2.1,
      ← habclattice.2.2.1, ← habclattice.2.2.2.1, ← habclattice.2.2.2.2.1, ← habclattice.2.2.2.2.2]
  have hd_ne : d ≠ 0 := by
    intro hd0
    have h_zero : ((b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)) = 0 := by
      rw [← hd_cast, hd0, Int.cast_zero]
    rw [h_zero] at hid'
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at hid'
    exact (ne_of_gt (mul_pos (mul_pos hab_pos hac_pos) hbc_pos)) hid'
  have hd_sq : (1 : ℝ) ≤ ((b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)) ^ 2 := by
    rw [← hd_cast]
    have h1 : (1 : ℤ) ≤ d ^ 2 := by
      rw [← Int.natAbs_sq]
      exact_mod_cast Nat.one_le_pow 2 d.natAbs (Int.natAbs_pos.mpr hd_ne)
    exact_mod_cast h1
  have h_prod_sq : (2 * R) ^ 2 ≤ (√((a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2) *
      √((a.1 - c.1) ^ 2 + (a.2 - c.2) ^ 2) * √((b.1 - c.1) ^ 2 + (b.2 - c.2) ^ 2)) ^ 2 := by
    simp only [mul_pow]
    rw [Real.sq_sqrt hab_pos.le, Real.sq_sqrt hac_pos.le, Real.sq_sqrt hbc_pos.le, hid']
    calc 2 ^ 2 * R ^ 2 = 4 * R ^ 2 * 1 := by ring
      _ ≤ 4 * R ^ 2 * ((b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)) ^ 2 :=
          mul_le_mul_of_nonneg_left hd_sq (by positivity)
  exact le_of_sq_le_sq h_prod_sq (by positivity)

end Thsis.Unit80
