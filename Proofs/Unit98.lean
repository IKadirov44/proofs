import Statements.PutnamBench.Putnam1973B1

open Nat Set MeasureTheory Topology Filter
open PutnamBench

namespace Thsis.Unit98

/-- Unit 98: PutnamBench.putnam_1973_b1 (Putnam 1973 B1). Prove exactly this statement; do not change it. -/
theorem proof (n : ℕ)
(a : Finset.Icc 1 (2 * n + 1) → ℤ)
(h_remove : ∀ S : Finset (Finset.Icc 1 (2 * n + 1)), S.card = 2*n → ∃ T, T ⊆ S ∧ T.card = n ∧ ∑ i ∈ T, a i = ∑ i ∈ (S \ T), a i)
: ∀ i j : Finset.Icc 1 (2 * n + 1), a i = a j := by
  have h_univ_card : (Finset.univ : Finset (Finset.Icc 1 (2 * n + 1))).card = 2 * n + 1 := by
    rw [Finset.card_univ, Fintype.card_coe, Nat.card_Icc]
    omega
  have h_dvd : ∀ k : ℕ, ∀ f : Finset.Icc 1 (2 * n + 1) → ℤ,
      (∀ S : Finset (Finset.Icc 1 (2 * n + 1)), S.card = 2 * n →
        ∃ T, T ⊆ S ∧ T.card = n ∧ ∑ i ∈ T, f i = ∑ i ∈ (S \ T), f i) →
      ∀ i j : Finset.Icc 1 (2 * n + 1), (2 ^ k : ℤ) ∣ f i - f j := by
    intro k
    induction k with
    | zero =>
      intro f _ i j
      simp
    | succ k ih =>
      intro f hf i j
      have h_two : ∀ x y : Finset.Icc 1 (2 * n + 1), (2 : ℤ) ∣ f x - f y := by
        have h_sum_sub : ∀ x : Finset.Icc 1 (2 * n + 1),
            ∃ s : ℤ, ∑ t : Finset.Icc 1 (2 * n + 1), f t - f x = 2 * s := by
          intro x
          let S : Finset (Finset.Icc 1 (2 * n + 1)) := Finset.univ.erase x
          have hS : S.card = 2 * n := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ x), h_univ_card]
            omega
          obtain ⟨T, hT_sub, _, hT_sum⟩ := hf S hS
          refine ⟨∑ t ∈ T, f t, ?_⟩
          have h_add := Finset.add_sum_erase Finset.univ f (Finset.mem_univ x)
          have h_part := Finset.sum_sdiff hT_sub (f := f)
          change ∑ t ∈ S \ T, f t + ∑ t ∈ T, f t = ∑ t ∈ S, f t at h_part
          linarith
        intro x y
        obtain ⟨sx, hsx⟩ := h_sum_sub x
        obtain ⟨sy, hsy⟩ := h_sum_sub y
        refine ⟨sy - sx, ?_⟩
        linarith
      let i₀ : Finset.Icc 1 (2 * n + 1) := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
      let g : Finset.Icc 1 (2 * n + 1) → ℤ := fun x => (f x - f i₀) / 2
      have hg_mul : ∀ x, 2 * g x = f x - f i₀ := fun x =>
        Int.mul_ediv_cancel' (h_two x i₀)
      have hg : ∀ S : Finset (Finset.Icc 1 (2 * n + 1)), S.card = 2 * n →
          ∃ T, T ⊆ S ∧ T.card = n ∧ ∑ t ∈ T, g t = ∑ t ∈ (S \ T), g t := by
        intro S hS
        obtain ⟨T, hT_sub, hT_card, hT_sum⟩ := hf S hS
        refine ⟨T, hT_sub, hT_card, ?_⟩
        apply mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0)
        rw [Finset.mul_sum, Finset.mul_sum]
        have h_lhs : ∑ t ∈ T, 2 * g t = ∑ t ∈ T, f t - (T.card : ℤ) * f i₀ := by
          simp_rw [hg_mul, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
        have h_rhs : ∑ t ∈ S \ T, 2 * g t = ∑ t ∈ S \ T, f t - ((S \ T).card : ℤ) * f i₀ := by
          simp_rw [hg_mul, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
        have h_sdiff_card : (S \ T).card = n := by
          rw [Finset.card_sdiff_of_subset hT_sub, hS, hT_card]
          omega
        rw [h_lhs, h_rhs, hT_sum, hT_card, h_sdiff_card]
      obtain ⟨c, hc⟩ := ih g hg i j
      refine ⟨c, ?_⟩
      have h_eq : f i - f j = 2 * (g i - g j) := by
        have hi := hg_mul i
        have hj := hg_mul j
        linarith
      rw [h_eq, hc, _root_.pow_succ']
      ring
  intro i j
  by_contra h_ne
  have h_sub_ne : a i - a j ≠ 0 := sub_ne_zero.mpr h_ne
  have h_pos : 0 < (a i - a j).natAbs := Int.natAbs_pos.mpr h_sub_ne
  have h_dvd_nat : 2 ^ (a i - a j).natAbs ∣ (a i - a j).natAbs := by
    have h1 := h_dvd (a i - a j).natAbs a h_remove i j
    exact_mod_cast Int.natCast_dvd.mp h1
  have h_le : 2 ^ (a i - a j).natAbs ≤ (a i - a j).natAbs := Nat.le_of_dvd h_pos h_dvd_nat
  exact absurd h_le (not_le_of_gt Nat.lt_two_pow_self)

end Thsis.Unit98

