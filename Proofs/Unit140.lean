import Statements.PutnamBench.Putnam1985B3

open Set Filter Topology Real Polynomial Function
open PutnamBench

namespace Thsis.Unit140

/-- Unit 140: PutnamBench.putnam_1985_b3 (Putnam 1985 B3). Prove exactly this statement; do not change it. -/
theorem proof (a : ℕ → ℕ → ℕ)
(apos : ∀ m n : ℕ, a m n > 0)
(ha : ∀ k : ℕ, k > 0 → {(m, n) : ℕ × ℕ | m > 0 ∧ n > 0 ∧ a m n = k}.encard = 8)
: (∃ m n, m > 0 ∧ n > 0 ∧ a m n > m * n) := by
  by_contra hle
  push Not at hle
  suffices hmain : ∀ (K : ℕ) (B : ℕ → Finset (ℕ × ℕ)),
      K = 2 ^ 17 →
      (∀ j, B j = Finset.Ico (2 ^ j) (2 ^ (j + 1)) ×ˢ Finset.Icc 1 (2 ^ (16 - j))) →
      False from hmain (2 ^ 17) (fun j => Finset.Ico (2 ^ j) (2 ^ (j + 1)) ×ˢ Finset.Icc 1 (2 ^ (16 - j))) rfl (fun _ => rfl)
  intro K B hK hB_def
  let T : Finset (ℕ × ℕ) := (Finset.Icc 1 K ×ˢ Finset.Icc 1 K).filter (fun p => p.1 * p.2 ≤ K)
  have hB_sub : ∀ j ∈ Finset.range 17, B j ⊆ T := by
    intro j hj ⟨m, n⟩ hmn
    rw [Finset.mem_range] at hj
    rw [hB_def] at hmn
    simp only [Finset.mem_product, Finset.mem_Ico, Finset.mem_Icc] at hmn
    simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    have h2j : 1 ≤ 2 ^ j := Nat.one_le_pow _ _ (by norm_num)
    have h2j1 : 2 ^ (j + 1) ≤ K := by rw [hK]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2_16 : 2 ^ (16 - j) ≤ K := by rw [hK]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have hpow_eq : 2 ^ (j + 1) * 2 ^ (16 - j) = K := by
      rw [hK, ← pow_add]
      congr 1
      omega
    have hmul_le : m * n ≤ K := by
      have h1 : m * n ≤ 2 ^ (j + 1) * 2 ^ (16 - j) := by
        calc m * n ≤ 2 ^ (j + 1) * n := Nat.mul_le_mul_right n hmn.1.2.le
          _ ≤ 2 ^ (j + 1) * 2 ^ (16 - j) := Nat.mul_le_mul_left _ hmn.2.2
      omega
    exact ⟨⟨⟨by omega, by omega⟩, ⟨hmn.2.1, by omega⟩⟩, hmul_le⟩
  have hB_disj : Set.PairwiseDisjoint (Finset.range 17 : Set ℕ) B := by
    intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro ⟨m, n⟩ hmi hmj
    rw [hB_def] at hmi hmj
    simp only [Finset.mem_product, Finset.mem_Ico] at hmi hmj
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · have : 2 ^ (i + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    · have : 2 ^ (j + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
  have hB_card : ∀ j ∈ Finset.range 17, (B j).card = 2 ^ 16 := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [hB_def]
    simp only [Finset.card_product, Nat.card_Ico, Nat.card_Icc, Nat.add_sub_cancel]
    have hsub : 2 ^ (j + 1) - 2 ^ j = 2 ^ j := by
      rw [pow_succ]
      omega
    rw [hsub, ← pow_add]
    congr 1
    omega
  have hT_lb : 17 * 2 ^ 16 ≤ T.card := by
    have hunion_sub : (Finset.range 17).biUnion B ⊆ T := by
      intro x hx
      rcases Finset.mem_biUnion.mp hx with ⟨j, hj, hxj⟩
      exact hB_sub j hj hxj
    have hcard_le : ((Finset.range 17).biUnion B).card ≤ T.card := Finset.card_le_card hunion_sub
    have hbi : ((Finset.range 17).biUnion B).card = ∑ j ∈ Finset.range 17, (B j).card :=
      Finset.card_biUnion hB_disj
    rw [hbi, Finset.sum_congr rfl hB_card, Finset.sum_const, Finset.card_range, smul_eq_mul] at hcard_le
    exact hcard_le
  have hT_ub : T.card ≤ 8 * K := by
    have hmap : ∀ p ∈ T, a p.1 p.2 ∈ Finset.Icc 1 K := by
      intro ⟨m, n⟩ hp
      simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
      refine Finset.mem_Icc.mpr ⟨apos m n, ?_⟩
      exact le_trans (hle m n (by omega) (by omega)) hp.2
    have hfib := Finset.card_eq_sum_card_fiberwise hmap
    have hle8 : ∀ k ∈ Finset.Icc 1 K, (T.filter (fun p => a p.1 p.2 = k)).card ≤ 8 := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      have hsub_set : (T.filter (fun p => a p.1 p.2 = k) : Set (ℕ × ℕ)) ⊆
          {(m, n) : ℕ × ℕ | m > 0 ∧ n > 0 ∧ a m n = k} := by
        intro ⟨m, n⟩ hmn
        simp only [Finset.mem_coe, Finset.mem_filter, T, Finset.mem_product, Finset.mem_Icc] at hmn
        exact ⟨by omega, by omega, hmn.2⟩
      have henc := Set.encard_le_encard hsub_set
      rw [Set.encard_coe_eq_coe_finsetCard, ha k hk.1] at henc
      exact_mod_cast henc
    rw [hfib]
    calc ∑ k ∈ Finset.Icc 1 K, (T.filter (fun p => a p.1 p.2 = k)).card
        ≤ ∑ _k ∈ Finset.Icc 1 K, 8 := Finset.sum_le_sum hle8
      _ = 8 * K := by simp [Nat.card_Icc, mul_comm]
  rw [hK] at hT_ub
  have hcontra : 17 * 2 ^ 16 ≤ 8 * (2 ^ 17) := le_trans hT_lb hT_ub
  norm_num at hcontra

end Thsis.Unit140
