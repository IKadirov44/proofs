import Statements.PutnamBench.Putnam1980A4

open PutnamBench

namespace Thsis.Unit128

private lemma sqrt2_add_sqrt3_lt_four : Real.sqrt 2 + Real.sqrt 3 < 4 := by
  have h2 : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have h3 : Real.sqrt 3 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  linarith

private lemma two_mul_sq_ne_three_mul_sq {b c : ℤ} (hbc : b ≠ 0 ∨ c ≠ 0) :
    2 * b ^ 2 ≠ 3 * c ^ 2 := by
  have h_nat : ∀ (n : ℕ) (b c : ℤ), b.natAbs + c.natAbs ≤ n → b ≠ 0 ∨ c ≠ 0 →
      2 * b ^ 2 ≠ 3 * c ^ 2 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro b c hle hne heq
      have hb3 : (3 : ℤ) ∣ b := by
        have hmod : (2 * b ^ 2) % 3 = 0 := by rw [heq]; omega
        have hbm : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
        rcases hbm with h0 | h1 | h2
        · exact Int.dvd_of_emod_eq_zero h0
        · exfalso
          have : (2 * b ^ 2) % 3 = 2 * (b % 3) ^ 2 % 3 := by simp [sq, Int.mul_emod]
          rw [h1] at this
          omega
        · exfalso
          have : (2 * b ^ 2) % 3 = 2 * (b % 3) ^ 2 % 3 := by simp [sq, Int.mul_emod]
          rw [h2] at this
          omega
      rcases hb3 with ⟨b', rfl⟩
      have hc3 : (3 : ℤ) ∣ c := by
        have heq' : 6 * b' ^ 2 = c ^ 2 := by linarith
        have hmod : c ^ 2 % 3 = 0 := by rw [← heq']; omega
        have hcm : c % 3 = 0 ∨ c % 3 = 1 ∨ c % 3 = 2 := by omega
        rcases hcm with h0 | h1 | h2
        · exact Int.dvd_of_emod_eq_zero h0
        · exfalso
          have : c ^ 2 % 3 = (c % 3) ^ 2 % 3 := by simp [sq, Int.mul_emod]
          rw [h1] at this
          omega
        · exfalso
          have : c ^ 2 % 3 = (c % 3) ^ 2 % 3 := by simp [sq, Int.mul_emod]
          rw [h2] at this
          omega
      rcases hc3 with ⟨c', rfl⟩
      have heq'' : 2 * b' ^ 2 = 3 * c' ^ 2 := by
        have h1 : 2 * (3 * b') ^ 2 = 3 * (3 * c') ^ 2 := heq
        ring_nf at h1
        linarith
      have hne' : b' ≠ 0 ∨ c' ≠ 0 := by
        rcases hne with hb | hc
        · left; intro h; apply hb; simp [h]
        · right; intro h; apply hc; simp [h]
      have h_pos : 0 < b'.natAbs + c'.natAbs := by
        rcases hne' with hb' | hc'
        · exact Nat.add_pos_left (Int.natAbs_pos.mpr hb') _
        · exact Nat.add_pos_right _ (Int.natAbs_pos.mpr hc')
      have h_lt : b'.natAbs + c'.natAbs < (3 * b').natAbs + (3 * c').natAbs := by
        have h1 : (3 * b').natAbs = 3 * b'.natAbs := by
          rw [Int.natAbs_mul]; norm_num
        have h2 : (3 * c').natAbs = 3 * c'.natAbs := by
          rw [Int.natAbs_mul]; norm_num
        omega
      exact ih (b'.natAbs + c'.natAbs) (lt_of_lt_of_le h_lt hle) b' c' le_rfl hne' heq''
  exact h_nat (b.natAbs + c.natAbs) b c le_rfl hbc

private lemma sq_ne_three_mul_sq {a c : ℤ} (hac : a ≠ 0 ∨ c ≠ 0) :
    a ^ 2 ≠ 3 * c ^ 2 := by
  have h_nat : ∀ (n : ℕ) (a c : ℤ), a.natAbs + c.natAbs ≤ n → a ≠ 0 ∨ c ≠ 0 →
      a ^ 2 ≠ 3 * c ^ 2 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro a c hle hne heq
      have ha3 : (3 : ℤ) ∣ a := by
        have hmod : a ^ 2 % 3 = 0 := by rw [heq]; omega
        have ham : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
        rcases ham with h0 | h1 | h2
        · exact Int.dvd_of_emod_eq_zero h0
        · exfalso
          have : a ^ 2 % 3 = (a % 3) ^ 2 % 3 := by simp [sq, Int.mul_emod]
          rw [h1] at this
          omega
        · exfalso
          have : a ^ 2 % 3 = (a % 3) ^ 2 % 3 := by simp [sq, Int.mul_emod]
          rw [h2] at this
          omega
      rcases ha3 with ⟨a', rfl⟩
      have hc3 : (3 : ℤ) ∣ c := by
        have heq' : 3 * a' ^ 2 = c ^ 2 := by linarith
        have hmod : c ^ 2 % 3 = 0 := by rw [← heq']; omega
        have hcm : c % 3 = 0 ∨ c % 3 = 1 ∨ c % 3 = 2 := by omega
        rcases hcm with h0 | h1 | h2
        · exact Int.dvd_of_emod_eq_zero h0
        · exfalso
          have : c ^ 2 % 3 = (c % 3) ^ 2 % 3 := by simp [sq, Int.mul_emod]
          rw [h1] at this
          omega
        · exfalso
          have : c ^ 2 % 3 = (c % 3) ^ 2 % 3 := by simp [sq, Int.mul_emod]
          rw [h2] at this
          omega
      rcases hc3 with ⟨c', rfl⟩
      have heq'' : a' ^ 2 = 3 * c' ^ 2 := by
        have h1 : (3 * a') ^ 2 = 3 * (3 * c') ^ 2 := heq
        ring_nf at h1
        linarith
      have hne' : a' ≠ 0 ∨ c' ≠ 0 := by
        rcases hne with ha | hc
        · left; intro h; apply ha; simp [h]
        · right; intro h; apply hc; simp [h]
      have h_lt : a'.natAbs + c'.natAbs < (3 * a').natAbs + (3 * c').natAbs := by
        have h1 : (3 * a').natAbs = 3 * a'.natAbs := by rw [Int.natAbs_mul]; norm_num
        have h2 : (3 * c').natAbs = 3 * c'.natAbs := by rw [Int.natAbs_mul]; norm_num
        rcases hne' with ha' | hc'
        · have := Int.natAbs_pos.mpr ha'; omega
        · have := Int.natAbs_pos.mpr hc'; omega
      exact ih (a'.natAbs + c'.natAbs) (lt_of_lt_of_le h_lt hle) a' c' le_rfl hne' heq''
  exact h_nat (a.natAbs + c.natAbs) a c le_rfl hac

/-- Unit 128: PutnamBench.putnam_1980_a4 (Putnam 1980 A4). Prove exactly this statement; do not change it. -/
theorem proof (abcvals : ℤ → ℤ → ℤ → Prop)
    (habcvals : ∀ a b c : ℤ, abcvals a b c ↔ ¬(a = 0 ∧ b = 0 ∧ c = 0) ∧ |a| < 1000000 ∧ |b| < 1000000 ∧ |c| < 1000000) :
    (∃ a b c : ℤ,
      abcvals a b c ∧
      |a + b * Real.sqrt 2 + c * Real.sqrt 3| < 10 ^ (-(11 : ℝ))) ∧
      (∀ a b c : ℤ, abcvals a b c → |a + b * Real.sqrt 2 + c * Real.sqrt 3| > 10 ^ (-(21 : ℝ))) := by
  constructor
  · let T := Fin 1000000 × Fin 1000000 × Fin 1000000
    let K : ℕ := 6 * 10 ^ 17
    let s : T → ℝ := fun t => (t.1 : ℝ) + (t.2.1 : ℝ) * Real.sqrt 2 + (t.2.2 : ℝ) * Real.sqrt 3
    have hs_nonneg : ∀ t : T, 0 ≤ s t := by
      intro t
      dsimp [s]
      positivity
    have hs_lt : ∀ t : T, s t < 5 * 10 ^ 6 := by
      intro t
      dsimp [s]
      have h1 : (t.1 : ℝ) < 10 ^ 6 := by exact_mod_cast t.1.isLt
      have h2 : (t.2.1 : ℝ) < 10 ^ 6 := by exact_mod_cast t.2.1.isLt
      have h3 : (t.2.2 : ℝ) < 10 ^ 6 := by exact_mod_cast t.2.2.isLt
      have hsqrt2 : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
      have hsqrt3 : Real.sqrt 3 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
      have h2' : (t.2.1 : ℝ) * Real.sqrt 2 < 2 * 10 ^ 6 := by
        nlinarith [Real.sqrt_nonneg 2, (Nat.cast_nonneg (α := ℝ) t.2.1)]
      have h3' : (t.2.2 : ℝ) * Real.sqrt 3 < 2 * 10 ^ 6 := by
        nlinarith [Real.sqrt_nonneg 3, (Nat.cast_nonneg (α := ℝ) t.2.2)]
      linarith
    let f : T → Fin K := fun t =>
      ⟨Nat.floor (s t * (K : ℝ) / (5 * 10 ^ 6)), by
        rw [Nat.floor_lt (div_nonneg (mul_nonneg (hs_nonneg t) (Nat.cast_nonneg K)) (by norm_num))]
        rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 5 * 10 ^ 6)]
        have hK_pos : (0 : ℝ) < K := by dsimp [K]; norm_num
        nlinarith [hs_lt t]⟩
    have hcard : Fintype.card (Fin K) < Fintype.card T := by
      simp only [Fintype.card_fin, Fintype.card_prod, T, K]
      norm_num
    rcases Fintype.exists_ne_map_eq_of_card_lt f hcard with ⟨t₁, t₂, hne, hfeq⟩
    have hfval : Nat.floor (s t₁ * (K : ℝ) / (5 * 10 ^ 6)) =
        Nat.floor (s t₂ * (K : ℝ) / (5 * 10 ^ 6)) := by
      exact congr_arg Fin.val hfeq
    let a : ℤ := (t₁.1 : ℤ) - (t₂.1 : ℤ)
    let b : ℤ := (t₁.2.1 : ℤ) - (t₂.2.1 : ℤ)
    let c : ℤ := (t₁.2.2 : ℤ) - (t₂.2.2 : ℤ)
    refine ⟨a, b, c, ?_, ?_⟩
    · rw [habcvals]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro ⟨ha, hb, hc⟩
        apply hne
        ext
        · exact_mod_cast (sub_eq_zero.mp ha)
        · exact_mod_cast (sub_eq_zero.mp hb)
        · exact_mod_cast (sub_eq_zero.mp hc)
      · rw [abs_lt]; constructor <;> omega
      · rw [abs_lt]; constructor <;> omega
      · rw [abs_lt]; constructor <;> omega
    · have h_eq_s : (a : ℝ) + (b : ℝ) * Real.sqrt 2 + (c : ℝ) * Real.sqrt 3 = s t₁ - s t₂ := by
        dsimp [a, b, c, s]
        push_cast
        ring
      rw [h_eq_s]
      have h_diff_lt : |s t₁ - s t₂| * (K : ℝ) / (5 * 10 ^ 6) < 1 := by
        have h1_le : (Nat.floor (s t₁ * (K : ℝ) / (5 * 10 ^ 6)) : ℝ) ≤ s t₁ * (K : ℝ) / (5 * 10 ^ 6) :=
          Nat.floor_le (div_nonneg (mul_nonneg (hs_nonneg t₁) (Nat.cast_nonneg K)) (by norm_num))
        have h1_lt : s t₁ * (K : ℝ) / (5 * 10 ^ 6) < (Nat.floor (s t₁ * (K : ℝ) / (5 * 10 ^ 6)) : ℝ) + 1 :=
          Nat.lt_floor_add_one _
        have h2_le : (Nat.floor (s t₂ * (K : ℝ) / (5 * 10 ^ 6)) : ℝ) ≤ s t₂ * (K : ℝ) / (5 * 10 ^ 6) :=
          Nat.floor_le (div_nonneg (mul_nonneg (hs_nonneg t₂) (Nat.cast_nonneg K)) (by norm_num))
        have h2_lt : s t₂ * (K : ℝ) / (5 * 10 ^ 6) < (Nat.floor (s t₂ * (K : ℝ) / (5 * 10 ^ 6)) : ℝ) + 1 :=
          Nat.lt_floor_add_one _
        rw [hfval] at h1_le h1_lt
        have h_sub : |s t₁ * (K : ℝ) / (5 * 10 ^ 6) - s t₂ * (K : ℝ) / (5 * 10 ^ 6)| < 1 := by
          rw [abs_lt]; constructor <;> linarith
        have h_fac : |s t₁ * (K : ℝ) / (5 * 10 ^ 6) - s t₂ * (K : ℝ) / (5 * 10 ^ 6)| =
            |s t₁ - s t₂| * (K : ℝ) / (5 * 10 ^ 6) := by
          have h_eq : s t₁ * (K : ℝ) / (5 * 10 ^ 6) - s t₂ * (K : ℝ) / (5 * 10 ^ 6) =
              (s t₁ - s t₂) * ((K : ℝ) / (5 * 10 ^ 6)) := by ring
          have h_pos : (0 : ℝ) < (K : ℝ) / (5 * 10 ^ 6) := by dsimp [K]; positivity
          rw [h_eq, abs_mul, abs_of_pos h_pos]
          ring
        linarith
      have h_pow : (10 : ℝ) ^ (-(11 : ℝ)) = (10 ^ 11 : ℝ)⁻¹ := by
        rw [Real.rpow_neg (by norm_num)]
        norm_num
      rw [h_pow]
      have h_mul : |s t₁ - s t₂| < (5 * 10 ^ 6 : ℝ) / (K : ℝ) := by
        rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < K)]
        have h_mul2 := (div_lt_one (by norm_num : (0 : ℝ) < 5 * 10 ^ 6)).mp h_diff_lt
        linarith
      have h_cmp : (5 * 10 ^ 6 : ℝ) / (K : ℝ) < (10 ^ 11 : ℝ)⁻¹ := by
        norm_num
      exact lt_trans h_mul h_cmp
  · intro a b c habc
    rw [habcvals] at habc
    rcases habc with ⟨hne, ha, hb, hc⟩
    let P_int : ℤ := (a ^ 2 + 2 * b ^ 2 - 3 * c ^ 2) ^ 2 - 8 * a ^ 2 * b ^ 2
    have hP_ne : P_int ≠ 0 := by
      intro h0
      have heq : (a ^ 2 + 2 * b ^ 2 - 3 * c ^ 2) ^ 2 = 2 * (2 * a * b) ^ 2 := by
        dsimp [P_int] at h0
        linarith
      by_cases hab : 2 * a * b = 0
      · have hab0 : a = 0 ∨ b = 0 := by
          rcases mul_eq_zero.mp hab with ha2 | hb0
          · left; omega
          · right; exact hb0
        rw [hab] at heq
        have h0' : a ^ 2 + 2 * b ^ 2 - 3 * c ^ 2 = 0 := by nlinarith
        rcases hab0 with rfl | rfl
        · have hbc : b ≠ 0 ∨ c ≠ 0 := by
            by_contra h
            push Not at h
            exact hne ⟨rfl, h.1, h.2⟩
          exact two_mul_sq_ne_three_mul_sq hbc (by linarith)
        · have hac : a ≠ 0 ∨ c ≠ 0 := by
            by_contra h
            push Not at h
            exact hne ⟨h.1, rfl, h.2⟩
          exact sq_ne_three_mul_sq hac (by linarith)
      · have h_irr := irrational_sqrt_two
        have h_abs_sq : ((|a ^ 2 + 2 * b ^ 2 - 3 * c ^ 2| : ℤ) : ℝ) ^ 2 =
            2 * ((|2 * a * b| : ℤ) : ℝ) ^ 2 := by
          have h_int : (|a ^ 2 + 2 * b ^ 2 - 3 * c ^ 2| : ℤ) ^ 2 = 2 * (|2 * a * b| : ℤ) ^ 2 := by
            rw [sq_abs, sq_abs]; exact heq
          exact_mod_cast h_int
        have h_den_pos : (0 : ℝ) < ((|2 * a * b| : ℤ) : ℝ) := by
          exact_mod_cast abs_pos.mpr hab
        have h_rat : Real.sqrt 2 = ((|a ^ 2 + 2 * b ^ 2 - 3 * c ^ 2| : ℤ) : ℝ) / ((|2 * a * b| : ℤ) : ℝ) := by
          rw [eq_div_iff h_den_pos.ne']
          have h_sq_eq : (Real.sqrt 2 * ((|2 * a * b| : ℤ) : ℝ)) ^ 2 =
              ((|a ^ 2 + 2 * b ^ 2 - 3 * c ^ 2| : ℤ) : ℝ) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by norm_num)]
            linarith
          have h_lhs_nonneg : 0 ≤ Real.sqrt 2 * ((|2 * a * b| : ℤ) : ℝ) := by positivity
          have h_rhs_nonneg : 0 ≤ ((|a ^ 2 + 2 * b ^ 2 - 3 * c ^ 2| : ℤ) : ℝ) := by positivity
          nlinarith
        exact h_irr ⟨((|a ^ 2 + 2 * b ^ 2 - 3 * c ^ 2| : ℤ) : ℚ) / ((|2 * a * b| : ℤ) : ℚ), by
          simp only [Rat.cast_div, Rat.cast_intCast]; exact h_rat.symm⟩
    have hP_abs_ge : (1 : ℝ) ≤ |(P_int : ℝ)| := by
      have h1 : (1 : ℤ) ≤ |P_int| := Int.one_le_abs hP_ne
      exact_mod_cast h1
    let f1 : ℝ := (a : ℝ) + (b : ℝ) * Real.sqrt 2 + (c : ℝ) * Real.sqrt 3
    let f2 : ℝ := (a : ℝ) + (b : ℝ) * Real.sqrt 2 - (c : ℝ) * Real.sqrt 3
    let f3 : ℝ := (a : ℝ) - (b : ℝ) * Real.sqrt 2 + (c : ℝ) * Real.sqrt 3
    let f4 : ℝ := (a : ℝ) - (b : ℝ) * Real.sqrt 2 - (c : ℝ) * Real.sqrt 3
    have hP_eq : (P_int : ℝ) = f1 * f2 * f3 * f4 := by
      dsimp [P_int, f1, f2, f3, f4]
      push_cast
      have h12 : ((a : ℝ) + b * Real.sqrt 2 + c * Real.sqrt 3) *
          ((a : ℝ) + b * Real.sqrt 2 - c * Real.sqrt 3) =
          ((a : ℝ) ^ 2 + 2 * b ^ 2 - 3 * c ^ 2) + 2 * a * b * Real.sqrt 2 := by
        have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        ring_nf
        rw [hs2, hs3]
      have h34 : ((a : ℝ) - b * Real.sqrt 2 + c * Real.sqrt 3) *
          ((a : ℝ) - b * Real.sqrt 2 - c * Real.sqrt 3) =
          ((a : ℝ) ^ 2 + 2 * b ^ 2 - 3 * c ^ 2) - 2 * a * b * Real.sqrt 2 := by
        have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        ring_nf
        rw [hs2, hs3]
      calc (((a : ℝ) ^ 2 + 2 * b ^ 2 - 3 * c ^ 2) ^ 2 - 8 * a ^ 2 * b ^ 2)
          = (((a : ℝ) ^ 2 + 2 * b ^ 2 - 3 * c ^ 2) ^ 2 - (2 * a * b) ^ 2 * (Real.sqrt 2 ^ 2)) := by
              rw [Real.sq_sqrt (by norm_num)]; ring
        _ = (((a : ℝ) ^ 2 + 2 * b ^ 2 - 3 * c ^ 2) + 2 * a * b * Real.sqrt 2) *
              (((a : ℝ) ^ 2 + 2 * b ^ 2 - 3 * c ^ 2) - 2 * a * b * Real.sqrt 2) := by ring
        _ = _ := by rw [← h12, ← h34]; ring
    have ha_real : |(a : ℝ)| < 10 ^ 6 := by exact_mod_cast ha
    have hb_real : |(b : ℝ)| < 10 ^ 6 := by exact_mod_cast hb
    have hc_real : |(c : ℝ)| < 10 ^ 6 := by exact_mod_cast hc
    have h_bound_all : ∀ s2 s3 : ℝ, |s2| = 1 → |s3| = 1 →
        |(a : ℝ) + s2 * (b : ℝ) * Real.sqrt 2 + s3 * (c : ℝ) * Real.sqrt 3| < 5 * 10 ^ 6 := by
      intro s2 s3 hs2 hs3
      have hsqrt2 : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
      have hsqrt3 : Real.sqrt 3 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
      calc |(a : ℝ) + s2 * (b : ℝ) * Real.sqrt 2 + s3 * (c : ℝ) * Real.sqrt 3|
          ≤ |(a : ℝ) + s2 * (b : ℝ) * Real.sqrt 2| + |s3 * (c : ℝ) * Real.sqrt 3| := abs_add_le _ _
        _ ≤ |(a : ℝ)| + |s2 * (b : ℝ) * Real.sqrt 2| + |s3 * (c : ℝ) * Real.sqrt 3| := by
            gcongr; exact abs_add_le _ _
        _ = |(a : ℝ)| + |s2| * |(b : ℝ)| * Real.sqrt 2 + |s3| * |(c : ℝ)| * Real.sqrt 3 := by
            simp only [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        _ = |(a : ℝ)| + |(b : ℝ)| * Real.sqrt 2 + |(c : ℝ)| * Real.sqrt 3 := by
            rw [hs2, hs3, one_mul, one_mul]
        _ < 10 ^ 6 + 10 ^ 6 * 2 + 10 ^ 6 * 2 := by
            have hb_lt : |(b : ℝ)| * Real.sqrt 2 < 10 ^ 6 * 2 := by
              nlinarith [abs_nonneg (b : ℝ), Real.sqrt_nonneg 2]
            have hc_lt : |(c : ℝ)| * Real.sqrt 3 < 10 ^ 6 * 2 := by
              nlinarith [abs_nonneg (c : ℝ), Real.sqrt_nonneg 3]
            linarith
        _ = 5 * 10 ^ 6 := by ring
    have hf2_lt : |f2| < 5 * 10 ^ 6 := by
      have h := h_bound_all 1 (-1) (by norm_num) (by norm_num)
      convert h using 2; dsimp [f2]; ring
    have hf3_lt : |f3| < 5 * 10 ^ 6 := by
      have h := h_bound_all (-1) 1 (by norm_num) (by norm_num)
      convert h using 2; dsimp [f3]; ring
    have hf4_lt : |f4| < 5 * 10 ^ 6 := by
      have h := h_bound_all (-1) (-1) (by norm_num) (by norm_num)
      convert h using 2; dsimp [f4]; ring
    have hf234_lt : |f2 * f3 * f4| < (5 * 10 ^ 6) ^ 3 := by
      rw [abs_mul, abs_mul]
      have h23 : |f2| * |f3| < (5 * 10 ^ 6) ^ 2 := by
        nlinarith [abs_nonneg f2, abs_nonneg f3]
      nlinarith [abs_nonneg f4]
    have hP_abs_eq : |(P_int : ℝ)| = |f1| * |f2 * f3 * f4| := by
      have hP_eq' : (P_int : ℝ) = f1 * (f2 * f3 * f4) := by rw [hP_eq]; ring
      rw [hP_eq', abs_mul]
    have h_f1_pos : 0 < |f1| := by
      by_contra h
      have h0 : |f1| = 0 := le_antisymm (not_lt.mp h) (abs_nonneg f1)
      rw [h0, zero_mul] at hP_abs_eq
      linarith
    have h_pow : (10 : ℝ) ^ (-(21 : ℝ)) = (10 ^ 21 : ℝ)⁻¹ := by
      rw [Real.rpow_neg (by norm_num)]
      norm_num
    rw [gt_iff_lt, h_pow]
    change (10 ^ 21 : ℝ)⁻¹ < |f1|
    have h_prod : (1 : ℝ) < |f1| * (10 ^ 21 : ℝ) := by
      have h_234_le : |f2 * f3 * f4| < 10 ^ 21 := by
        have : (5 * 10 ^ 6 : ℝ) ^ 3 < 10 ^ 21 := by norm_num
        linarith
      nlinarith
    rw [inv_lt_iff_one_lt_mul₀ (by norm_num)]
    linarith

end Thsis.Unit128
