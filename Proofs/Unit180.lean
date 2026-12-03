import Statements.PutnamBench.Putnam1994B5

open Filter Topology
open PutnamBench

namespace Thsis.Unit180

private lemma one_sub_pow_le (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (k : ℕ) :
    (1 - ε) ^ k ≤ 1 - (k : ℝ) * ε + (k : ℝ) * ((k : ℝ) - 1) / 2 * ε ^ 2 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have h1ε : 0 ≤ 1 - ε := by linarith
    have hk_nonneg : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) / 2 * ε ^ 3 := by
      have hkk : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) := by
        cases k with
        | zero => simp
        | succ k' =>
          have : (0 : ℝ) ≤ (k' : ℝ) := Nat.cast_nonneg k'
          push_cast
          nlinarith
      positivity
    calc
      (1 - ε) ^ (k + 1) = (1 - ε) ^ k * (1 - ε) := by ring
      _ ≤ (1 - (k : ℝ) * ε + (k : ℝ) * ((k : ℝ) - 1) / 2 * ε ^ 2) * (1 - ε) :=
        mul_le_mul_of_nonneg_right ih h1ε
      _ = 1 - ((k + 1 : ℕ) : ℝ) * ε + ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1) / 2 * ε ^ 2 -
          (k : ℝ) * ((k : ℝ) - 1) / 2 * ε ^ 3 := by
        push_cast
        ring
      _ ≤ 1 - ((k + 1 : ℕ) : ℝ) * ε + ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1) / 2 * ε ^ 2 := by
        linarith

/-- Unit 180: PutnamBench.putnam_1994_b5 (Putnam 1994 B5). Prove exactly this statement; do not change it. -/
theorem proof (n : ℕ) (hn : n > 0)
  (f : ℝ → ℤ → ℤ)
  (hf : ∀ (α : ℝ) (x : ℤ), f α x = Int.floor (α * x)) :
  ∃ α : ℝ,
    ∀ k ∈ Set.Icc 1 n,
      ((f α)^[k] (n ^ 2) = n ^ 2 - k) ∧
      (f (α ^ k) (n ^ 2) = n ^ 2 - k) := by
  let ε : ℝ := 1 / (n : ℝ) ^ 2
  let α : ℝ := 1 - ε
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn2_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  have hε_pos : 0 < ε := by positivity
  have hε_le1 : ε ≤ 1 := by
    dsimp only [ε]
    rw [div_le_one hn2_pos]
    nlinarith
  have hiter : ∀ k : ℕ, k ≤ n → (f α)^[k] (n ^ 2 : ℤ) = (n ^ 2 : ℤ) - k := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk_le : k ≤ n := Nat.le_of_succ_le hk
      rw [Function.iterate_succ_apply', ih hk_le, hf]
      have hfloor : Int.floor (α * (((n ^ 2 : ℤ) - k : ℤ) : ℝ)) = (n ^ 2 : ℤ) - (k + 1 : ℕ) := by
        rw [Int.floor_eq_iff]
        have hkR : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hk
        have hnk_pos : (0 : ℝ) < (n : ℝ) ^ 2 - (k : ℝ) := by nlinarith
        have hnk_le : (n : ℝ) ^ 2 - (k : ℝ) ≤ (n : ℝ) ^ 2 := by
          have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          linarith
        have hprod_lo : ((n : ℝ) ^ 2 - (k : ℝ)) * ε ≤ 1 := by
          dsimp only [ε]
          rw [mul_one_div, div_le_one hn2_pos]
          exact hnk_le
        have hprod_pos : 0 < ((n : ℝ) ^ 2 - (k : ℝ)) * ε := mul_pos hnk_pos hε_pos
        push_cast
        constructor
        · dsimp only [α]
          nlinarith
        · dsimp only [α]
          nlinarith
      exact hfloor
  refine ⟨α, fun k hk => ?_⟩
  rcases hk with ⟨hk1, hkn⟩
  refine ⟨hiter k hkn, ?_⟩
  rw [hf]
  rw [Int.floor_eq_iff]
  have hbern : 1 + (k : ℝ) * (-ε) ≤ α ^ k := by
    have hneg : (-2 : ℝ) ≤ -ε := by linarith
    simpa [α, sub_eq_add_neg] using one_add_mul_le_pow hneg k
  have hpow_le : α ^ k ≤ 1 - (k : ℝ) * ε + (k : ℝ) * ((k : ℝ) - 1) / 2 * ε ^ 2 :=
    one_sub_pow_le ε (le_of_lt hε_pos) hε_le1 k
  have hkR1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have hkRn : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
  have hmul_ε : (n : ℝ) ^ 2 * ε = 1 := by
    dsimp only [ε]
    field_simp
  push_cast
  constructor
  · have := mul_le_mul_of_nonneg_right hbern (le_of_lt hn2_pos)
    nlinarith
  · have hquad : (k : ℝ) * ((k : ℝ) - 1) / 2 * ε ^ 2 * (n : ℝ) ^ 2 < 1 := by
      have h1 : ε ^ 2 * (n : ℝ) ^ 2 = 1 / (n : ℝ) ^ 2 := by
        dsimp only [ε]
        field_simp
      rw [mul_assoc, h1]
      have hkk : (k : ℝ) * ((k : ℝ) - 1) < (n : ℝ) ^ 2 := by nlinarith
      rw [div_mul_div_comm, div_lt_one (by positivity)]
      nlinarith
    have := mul_le_mul_of_nonneg_right hpow_le (le_of_lt hn2_pos)
    nlinarith

end Thsis.Unit180
