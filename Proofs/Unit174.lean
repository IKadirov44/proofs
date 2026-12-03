import Statements.PutnamBench.Putnam1994A1

open Filter Topology
open PutnamBench

namespace Thsis.Unit174

/-- Unit 174: PutnamBench.putnam_1994_a1 (Putnam 1994 A1). Prove exactly this statement; do not change it. -/
theorem proof (a : ℕ → ℝ)
    (ha : ∀ n ≥ 1, 0 < a n ∧ a n ≤ a (2 * n) + a (2 * n + 1)) :
    Tendsto (fun N : ℕ => ∑ n : Set.Icc 1 N, a n) atTop atTop := by
  have h_sum_double : ∀ B A : ℕ, A ≤ B →
      ∑ n ∈ Finset.Ico (2 * A) (2 * B), a n =
      ∑ m ∈ Finset.Ico A B, (a (2 * m) + a (2 * m + 1)) := by
    intro B
    induction B with
    | zero =>
      intro A hAB
      have hA : A = 0 := Nat.le_zero.mp hAB
      subst hA
      simp
    | succ B ih =>
      intro A hAB
      rcases eq_or_lt_of_le hAB with rfl | hlt
      · simp
      · have hle : A ≤ B := Nat.lt_succ_iff.mp hlt
        have h2le : 2 * A ≤ 2 * B := Nat.mul_le_mul_left 2 hle
        rw [show 2 * (B + 1) = (2 * B + 1) + 1 by omega]
        rw [Finset.sum_Ico_succ_top (by omega : 2 * A ≤ 2 * B + 1)]
        rw [Finset.sum_Ico_succ_top h2le]
        rw [Finset.sum_Ico_succ_top hle]
        rw [ih A hle]
        ring
  let S : ℕ → ℝ := fun k => ∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), a n
  have hS0 : S 0 = a 1 := by
    dsimp [S]
    norm_num
  have hS_mono : ∀ k : ℕ, S k ≤ S (k + 1) := by
    intro k
    dsimp [S]
    have hpow : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k)
    rw [show 2 ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) by ring, show 2 ^ (k + 1) = 2 * 2 ^ k by ring]
    rw [h_sum_double (2 * 2 ^ k) (2 ^ k) (by omega)]
    refine Finset.sum_le_sum ?_
    intro m hm
    rw [Finset.mem_Ico] at hm
    have hm1 : m ≥ 1 := le_trans Nat.one_le_two_pow hm.1
    exact (ha m hm1).2
  have hS_ge : ∀ k : ℕ, a 1 ≤ S k := by
    intro k
    induction k with
    | zero => rw [hS0]
    | succ k ih => exact le_trans ih (hS_mono k)
  have hS_prefix : ∀ K : ℕ, ∑ k ∈ Finset.range K, S k = ∑ n ∈ Finset.Ico 1 (2 ^ K), a n := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ, ih]
      dsimp [S]
      exact Finset.sum_Ico_consecutive a Nat.one_le_two_pow
        (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ K))
  have ha1_pos : 0 < a 1 := (ha 1 le_rfl).1
  rw [tendsto_atTop_atTop]
  intro B
  obtain ⟨K, hK⟩ := exists_nat_gt (B / a 1)
  refine ⟨2 ^ K, fun N hN => ?_⟩
  have hBK : B ≤ (K : ℝ) * a 1 := by
    have h1 := (div_lt_iff₀ ha1_pos).mp hK
    linarith
  have h_sum_coe : (∑ n : Set.Icc 1 N, a n) = ∑ n ∈ Finset.Icc 1 N, a n := by
    rw [← Finset.sum_coe_sort (Finset.Icc 1 N)]
    let e : Set.Icc 1 N ≃ Finset.Icc 1 N :=
      { toFun := fun x => ⟨x.1, Finset.mem_Icc.mpr x.2⟩
        invFun := fun x => ⟨x.1, Finset.mem_Icc.mp x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact Fintype.sum_equiv e (fun x => a x) (fun x => a x) (fun _ => rfl)
  rw [h_sum_coe]
  have h_sub : Finset.Ico 1 (2 ^ K) ⊆ Finset.Icc 1 N := by
    intro n hn
    rw [Finset.mem_Ico] at hn
    rw [Finset.mem_Icc]
    exact ⟨hn.1, le_trans (Nat.le_of_lt hn.2) hN⟩
  have h_le_Ico : (K : ℝ) * a 1 ≤ ∑ n ∈ Finset.Ico 1 (2 ^ K), a n := by
    rw [← hS_prefix K]
    calc
      (K : ℝ) * a 1 = ∑ _k ∈ Finset.range K, a 1 := by simp
      _ ≤ ∑ k ∈ Finset.range K, S k := Finset.sum_le_sum (fun k _ => hS_ge k)
  have h_Ico_le_Icc : ∑ n ∈ Finset.Ico 1 (2 ^ K), a n ≤ ∑ n ∈ Finset.Icc 1 N, a n := by
    refine Finset.sum_le_sum_of_subset_of_nonneg h_sub ?_
    intro n hn _
    rw [Finset.mem_Icc] at hn
    exact (ha n hn.1).1.le
  linarith

end Thsis.Unit174
