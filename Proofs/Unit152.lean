import Statements.PutnamBench.Putnam1988B4

open Set Filter Topology
open PutnamBench

namespace Thsis.Unit152

private lemma sum_half_pow_exact (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (1 / 2 : ℝ) ^ n + (1 / 2 : ℝ) ^ N = 1 := by
  induction N with
  | zero => simp
  | succ k ihk =>
    have h_eq' : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h_eq', Finset.sum_insert (by simp)]
    have h_pow : (1 / 2 : ℝ) ^ (k + 1) + (1 / 2 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) ^ k := by
      rw [pow_succ]; ring
    linarith

private lemma sum_half_pow_le_one (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (1 / 2 : ℝ) ^ n ≤ 1 := by
  have h := sum_half_pow_exact N
  have h_pos : 0 ≤ (1 / 2 : ℝ) ^ N := by positivity
  linarith

/-- Unit 152: PutnamBench.putnam_1988_b4 (Putnam 1988 B4). Prove exactly this statement; do not change it. -/
theorem proof (a : ℕ → ℝ)
    (IsPosConv : (ℕ → ℝ) → Prop)
    (IsPosConv_def : ∀ a' : ℕ → ℝ, IsPosConv a' ↔
      (∀ n ≥ 1, a' n > 0) ∧
      (∃ s : ℝ, Tendsto (fun N : ℕ => ∑ n : Set.Icc 1 N, a' n) atTop (𝓝 s))) :
    (IsPosConv a) → IsPosConv (fun n : ℕ => (a n) ^ ((n : ℝ) / (n + 1))) := by
  intro ha
  rw [IsPosConv_def] at ha ⊢
  rcases ha with ⟨ha_pos, s, hs_tend⟩
  let b : ℕ → ℝ := fun n => (a n) ^ ((n : ℝ) / (n + 1))
  have hb_pos : ∀ n ≥ 1, b n > 0 := by
    intro n hn
    exact Real.rpow_pos_of_pos (ha_pos n hn) _
  refine ⟨hb_pos, ?_⟩
  have hb_le : ∀ n ≥ 1, b n ≤ 2 * a n + (1 / 2 : ℝ) ^ n := by
    intro n hn
    have ha_n : 0 < a n := ha_pos n hn
    have hn_pos : (0 : ℝ) < n + 1 := by positivity
    by_cases h_small : a n ≤ (1 / 2 : ℝ) ^ (n + 1)
    · have h_rpow : b n ≤ ((1 / 2 : ℝ) ^ (n + 1)) ^ ((n : ℝ) / (n + 1)) := by
        dsimp [b]
        exact Real.rpow_le_rpow ha_n.le h_small (by positivity)
      have h_eq : ((1 / 2 : ℝ) ^ (n + 1)) ^ ((n : ℝ) / (n + 1)) = (1 / 2 : ℝ) ^ n := by
        rw [← Real.rpow_natCast (1 / 2 : ℝ) (n + 1), ← Real.rpow_mul (by norm_num)]
        have h_exp : ((n + 1 : ℕ) : ℝ) * ((n : ℝ) / (n + 1)) = (n : ℝ) := by
          push_cast
          field_simp
        rw [h_exp, Real.rpow_natCast]
      rw [h_eq] at h_rpow
      linarith
    · push Not at h_small
      have h_inv_lt : (a n) ^ (-1 / ((n : ℝ) + 1)) < 2 := by
        have h_neg : (a n) ^ (-1 / ((n : ℝ) + 1)) < ((1 / 2 : ℝ) ^ (n + 1)) ^ (-1 / ((n : ℝ) + 1)) := by
          have h_neg_exp : -1 / ((n : ℝ) + 1) < 0 := div_neg_of_neg_of_pos (by norm_num) hn_pos
          exact Real.rpow_lt_rpow_of_neg (by positivity) h_small h_neg_exp
        have h_eq2 : ((1 / 2 : ℝ) ^ (n + 1)) ^ (-1 / ((n : ℝ) + 1)) = 2 := by
          rw [← Real.rpow_natCast (1 / 2 : ℝ) (n + 1), ← Real.rpow_mul (by norm_num)]
          have h_exp : ((n + 1 : ℕ) : ℝ) * (-1 / ((n : ℝ) + 1)) = -1 := by
            push_cast
            field_simp
          rw [h_exp, Real.rpow_neg (by norm_num), Real.rpow_one]
          norm_num
        linarith
      have h_split : b n = a n * (a n) ^ (-1 / ((n : ℝ) + 1)) := by
        dsimp [b]
        have h_radd := (Real.rpow_add ha_n 1 (-1 / ((n : ℝ) + 1))).symm
        rw [Real.rpow_one] at h_radd
        rw [h_radd]
        congr 1
        field_simp
        ring
      have h_lt : b n < 2 * a n := by
        rw [h_split]
        nlinarith
      have h_pow_pos : 0 < (1 / 2 : ℝ) ^ n := by positivity
      linarith
  have h_sum_coe : ∀ (f : ℕ → ℝ) (N : ℕ),
      (∑ n : Set.Icc 1 N, f n) = ∑ n ∈ Finset.Icc 1 N, f n := by
    intro f N
    have h_eq : (∑ n : Set.Icc 1 N, f n) = ∑ n : Finset.Icc 1 N, f n := by
      refine Fintype.sum_equiv (Equiv.setCongr (by ext x; simp)) _ _ (fun _ => rfl)
    rw [h_eq, Finset.sum_coe_sort (Finset.Icc 1 N) f]
  let Sa : ℕ → ℝ := fun N => ∑ n : Set.Icc 1 N, a n
  have hSa_mono : Monotone Sa := by
    apply monotone_nat_of_le_succ
    intro N
    dsimp [Sa]
    rw [h_sum_coe, h_sum_coe]
    have h_eq : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h_eq, Finset.sum_insert (by simp)]
    have := ha_pos (N + 1) (by omega)
    linarith
  have hSa_le : ∀ N : ℕ, Sa N ≤ s := fun N => hSa_mono.ge_of_tendsto hs_tend N
  let Sb : ℕ → ℝ := fun N => ∑ n : Set.Icc 1 N, b n
  have hSb_mono : Monotone Sb := by
    apply monotone_nat_of_le_succ
    intro N
    dsimp [Sb]
    rw [h_sum_coe, h_sum_coe]
    have h_eq : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h_eq, Finset.sum_insert (by simp)]
    have := hb_pos (N + 1) (by omega)
    linarith
  have hSb_bdd : BddAbove (Set.range Sb) := by
    refine ⟨2 * s + 1, ?_⟩
    rintro _ ⟨N, rfl⟩
    dsimp [Sb]
    rw [h_sum_coe]
    calc ∑ n ∈ Finset.Icc 1 N, b n
        ≤ ∑ n ∈ Finset.Icc 1 N, (2 * a n + (1 / 2 : ℝ) ^ n) := by
          apply Finset.sum_le_sum
          intro n hn
          rw [Finset.mem_Icc] at hn
          exact hb_le n hn.1
      _ = 2 * (∑ n ∈ Finset.Icc 1 N, a n) + ∑ n ∈ Finset.Icc 1 N, (1 / 2 : ℝ) ^ n := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ = 2 * Sa N + ∑ n ∈ Finset.Icc 1 N, (1 / 2 : ℝ) ^ n := by
          rw [← h_sum_coe a N]
      _ ≤ 2 * s + 1 := add_le_add (by linarith [hSa_le N]) (sum_half_pow_le_one N)
  exact ⟨⨆ N, Sb N, tendsto_atTop_ciSup hSb_mono hSb_bdd⟩

end Thsis.Unit152
