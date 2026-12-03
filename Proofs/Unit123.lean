import Statements.PutnamBench.Putnam1978B6

open Set Real Filter Topology Polynomial
open PutnamBench

namespace Thsis.Unit123

private lemma sum_sq_le_two_mul_weighted (b : ℕ → ℝ) (m : ℝ) (hm : 0 ≤ m)
    (hb : ∀ i : ℕ, 1 ≤ i → 0 ≤ b i ∧ b i ≤ m) (n : ℕ) :
    (∑ i ∈ Finset.Icc 1 n, b i) ^ 2 ≤ 2 * m * ∑ i ∈ Finset.Icc 1 n, (i : ℝ) * b i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsplit : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : n + 1 ∉ Finset.Icc 1 n := by
      simp only [Finset.mem_Icc]
      omega
    rw [hsplit, Finset.sum_insert hnot, Finset.sum_insert hnot]
    set S := ∑ i ∈ Finset.Icc 1 n, b i
    set T := ∑ i ∈ Finset.Icc 1 n, (i : ℝ) * b i
    have hb_succ := hb (n + 1) (by omega)
    have hS_le : S ≤ (n : ℝ) * m := by
      calc S ≤ ∑ _i ∈ Finset.Icc 1 n, m := Finset.sum_le_sum (fun i hi => (hb i (Finset.mem_Icc.mp hi).1).2)
        _ = (Finset.Icc 1 n).card * m := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = (n : ℝ) * m := by simp [Nat.card_Icc]
    have h1 : 2 * S * b (n + 1) ≤ 2 * ((n : ℝ) * m) * b (n + 1) := by nlinarith
    have h2 : b (n + 1) ^ 2 ≤ m * b (n + 1) := by nlinarith
    have h3 : 0 ≤ m * b (n + 1) := mul_nonneg hm hb_succ.1
    push_cast
    nlinarith

/-- Unit 123: PutnamBench.putnam_1978_b6 (Putnam 1978 B6). Prove exactly this statement; do not change it. -/
theorem proof (a : ℕ → ℕ → ℝ)
(ha : ∀ i j, a i j ∈ Icc 0 1)
(m n : ℕ)
(mnpos : m > 0 ∧ n > 0)
: ((∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 (m * i), a i j / i) ^ 2 ≤ 2 * m * ∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 (m * i), a i j) := by
  let b : ℕ → ℝ := fun i => (∑ j ∈ Finset.Icc 1 (m * i), a i j) / (i : ℝ)
  have hm : (0 : ℝ) ≤ (m : ℝ) := by positivity
  have hb : ∀ i : ℕ, 1 ≤ i → 0 ≤ b i ∧ b i ≤ (m : ℝ) := by
    intro i hi
    have hi_pos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast hi
    dsimp only [b]
    constructor
    · refine div_nonneg (Finset.sum_nonneg (fun j _ => (ha i j).1)) hi_pos.le
    · rw [div_le_iff₀ hi_pos]
      calc ∑ j ∈ Finset.Icc 1 (m * i), a i j
          ≤ ∑ _j ∈ Finset.Icc 1 (m * i), (1 : ℝ) := Finset.sum_le_sum (fun j _ => (ha i j).2)
        _ = ((Finset.Icc 1 (m * i)).card : ℝ) := by simp
        _ = (m : ℝ) * (i : ℝ) := by simp [Nat.card_Icc]
  have hineq := sum_sq_le_two_mul_weighted b (m : ℝ) hm hb n
  have hlhs : ∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 (m * i), a i j / (i : ℝ) =
      ∑ i ∈ Finset.Icc 1 n, b i := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    dsimp only [b]
    rw [Finset.sum_div]
  have hrhs : ∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 (m * i), a i j =
      ∑ i ∈ Finset.Icc 1 n, (i : ℝ) * b i := by
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hi_ne : (i : ℝ) ≠ 0 := by
      have : 1 ≤ i := (Finset.mem_Icc.mp hi).1
      exact_mod_cast (by omega : i ≠ 0)
    dsimp only [b]
    field_simp [hi_ne]
  rw [hlhs, hrhs]
  exact hineq

end Thsis.Unit123
