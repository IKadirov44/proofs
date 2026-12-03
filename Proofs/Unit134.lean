import Statements.PutnamBench.Putnam1982A5

open PutnamBench

namespace Thsis.Unit134

private lemma unit134_wlog (a b c d : ℤ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hac : a + c ≤ 1982)
    (hfrac : a * d + c * b < b * d)
    (hwlog : c * b ≤ a * d) :
    b * d < (b * d - a * d - c * b) * 1983 ^ 3 := by
  let k : ℤ := b * d - a * d - c * b
  have hk : 1 ≤ k := by dsimp [k]; omega
  by_contra hle
  push Not at hle
  have h4b : 4 * b < 9 * a := by
    have h1 : 18 * (a * d) ≥ 9 * (a * d + c * b) := by linarith
    have h2 : (a * d + c * b) = b * d - k := by dsimp [k]; omega
    have h3 : (8 * (b * d) : ℤ) < 9 * (a * d + c * b) := by nlinarith
    nlinarith
  have hab : a < b := by nlinarith
  have hd_le : d ≤ c * b + k := by
    have h1 : (b - a) * d = c * b + k := by dsimp [k]; ring
    have h2 : 1 ≤ b - a := by omega
    nlinarith
  have hbd_le : 16 * (b * d) ≤ c * (4 * b) ^ 2 + 16 * k * b := by
    have : b * d ≤ c * b ^ 2 + k * b := by nlinarith
    linarith
  have hc4b : c * (4 * b) ^ 2 < 81 * (a ^ 2 * c) := by
    have h1 : (4 * b) ^ 2 < (9 * a) ^ 2 := by nlinarith
    have h2 : c * (4 * b) ^ 2 < c * (9 * a) ^ 2 := mul_lt_mul_of_pos_left h1 hc
    linarith
  have hamgm : 27 * (a ^ 2 * c) ≤ 4 * (a + c) ^ 3 := by
    have hsq : 0 ≤ (a - 2 * c) ^ 2 * (4 * a + c) := mul_nonneg (sq_nonneg _) (by omega)
    linarith
  have hac3 : (a + c) ^ 3 ≤ 1982 ^ 3 := by
    have h1 : a + c ≤ 1982 := hac
    have h2 : 0 ≤ a + c := by omega
    nlinarith
  have h16b : 16 * k * b < 36 * 1982 * k := by
    have h1 : 4 * b < 9 * 1982 := by omega
    nlinarith
  have hfinal : 16 * (b * d) < 12 * 1982 ^ 3 + 36 * 1982 * k := by linarith
  have h12 : 12 * (1982 : ℤ) ^ 3 + 36 * 1982 * k < 16 * k * 1983 ^ 3 := by nlinarith
  linarith

/-- Unit 134: PutnamBench.putnam_1982_a5 (Putnam 1982 A5). Prove exactly this statement; do not change it. -/
theorem proof (a b c d : ℤ)
(hpos : a > 0 ∧ b > 0 ∧ c > 0 ∧ d > 0)
(hac : a + c ≤ 1982)
(hfrac : (a : ℝ) / b + (c : ℝ) / d < 1)
: (1 - (a : ℝ) / b - (c : ℝ) / d > 1 / 1983 ^ 3) := by
  rcases hpos with ⟨ha, hb, hc, hd⟩
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hfrac_int : a * d + c * b < b * d := by
    have h1 : ((a : ℝ) / b + (c : ℝ) / d) * (b * d) < 1 * (b * d) :=
      mul_lt_mul_of_pos_right hfrac (mul_pos hb_pos hd_pos)
    have h2 : (a : ℝ) * d + (c : ℝ) * b < (b : ℝ) * d := by
      have : ((a : ℝ) / b + (c : ℝ) / d) * (b * d) = (a : ℝ) * d + (c : ℝ) * b := by
        field_simp [hb_pos.ne', hd_pos.ne']
      linarith
    exact_mod_cast h2
  have hbd_lt : b * d < (b * d - a * d - c * b) * 1983 ^ 3 := by
    rcases le_total (c * b) (a * d) with hw | hw
    · exact unit134_wlog a b c d ha hb hc hd hac hfrac_int hw
    · have h' := unit134_wlog c d a b hc hd ha hb (by omega) (by linarith) hw
      linarith
  have hbd_real : ((b : ℝ) * d) < ((b : ℝ) * d - (a : ℝ) * d - (c : ℝ) * b) * 1983 ^ 3 := by
    exact_mod_cast hbd_lt
  rw [gt_iff_lt, div_lt_iff₀ (by positivity : (0 : ℝ) < 1983 ^ 3)]
  have hmul : (1 - (a : ℝ) / b - (c : ℝ) / d) * (1983 ^ 3 * (b * d)) > 1 * (b * d) := by
    have heq : (1 - (a : ℝ) / b - (c : ℝ) / d) * (1983 ^ 3 * (b * d)) =
        ((b : ℝ) * d - (a : ℝ) * d - (c : ℝ) * b) * 1983 ^ 3 := by
      field_simp [hb_pos.ne', hd_pos.ne']
    linarith
  have hpos_bd : (0 : ℝ) < (b : ℝ) * d := mul_pos hb_pos hd_pos
  nlinarith

end Thsis.Unit134
