import Statements.PutnamBench.Putnam1972B6

open EuclideanGeometry Filter Topology Set MeasureTheory Metric
open PutnamBench

namespace Thsis.Unit94

/-- Unit 94: PutnamBench.putnam_1972_b6 (Putnam 1972 B6). Prove exactly this statement; do not change it. -/
theorem proof (k : ℕ)
(hk : k ≥ 1)
(n : Fin k → ℤ)
(hn : ∀ i : Fin k, n i > 0)
(hn' : ∀ i j : Fin k, i < j → n i < n j)
(zpoly : ℂ → ℂ)
(hzpoly : zpoly = fun z => 1 + ∑ i : Fin k, z^(n i))
: ∀ z : ℂ, z ∈ ball 0 ((Real.sqrt 5 - 1)/2) → zpoly z ≠ 0 := by
  intro z hz
  rw [Metric.mem_ball, dist_zero_right] at hz
  set r : ℝ := ‖z‖
  have hr0 : 0 ≤ r := norm_nonneg z
  have hsqrt5_gt1 : 1 < Real.sqrt 5 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt5_lt3 : Real.sqrt 5 < 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hr1 : r < 1 := by linarith
  have h1r_pos : 0 < 1 - r := by linarith
  have h_r2_lt : r ^ 2 / (1 - r) < 1 := by
    rw [div_lt_one h1r_pos]
    set φ : ℝ := (Real.sqrt 5 - 1) / 2
    have hφ_pos : 0 < φ := by dsimp [φ]; linarith
    have hφ_eq : φ ^ 2 + φ = 1 := by
      dsimp [φ]
      ring_nf
      rw [Real.sq_sqrt (by norm_num)]
      ring
    have hr2_lt : r ^ 2 < φ ^ 2 := by nlinarith
    linarith
  have hgeom_bound : ∀ M : ℕ, ∑ m ∈ Finset.Ico 2 (M + 2), r ^ m < 1 := by
    intro M
    have hshift : ∑ m ∈ Finset.Ico 2 (M + 2), r ^ m = r ^ 2 * ∑ j ∈ Finset.range M, r ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun m _ => m - 2) ?_ ?_ ?_ ?_
      · intro m hm
        rw [Finset.mem_Ico] at hm
        rw [Finset.mem_range]
        omega
      · intro m₁ hm₁ m₂ hm₂ h
        rw [Finset.mem_Ico] at hm₁ hm₂
        omega
      · intro j hj
        rw [Finset.mem_range] at hj
        exact ⟨j + 2, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro m hm
        rw [Finset.mem_Ico] at hm
        rw [← pow_add, show 2 + (m - 2) = m by omega]
    have hsum_le : ∑ j ∈ Finset.range M, r ^ j ≤ 1 / (1 - r) := by
      rw [le_div_iff₀ h1r_pos]
      have hmul := geom_sum_mul r M
      have hrm : 0 ≤ r ^ M := pow_nonneg hr0 M
      linarith
    have hmul_le : r ^ 2 * ∑ j ∈ Finset.range M, r ^ j ≤ r ^ 2 * (1 / (1 - r)) :=
      mul_le_mul_of_nonneg_left hsum_le (sq_nonneg r)
    rw [mul_one_div] at hmul_le
    linarith
  let m : Fin k → ℕ := fun i => (n i).toNat
  have hm_pos : ∀ i, 0 < m i := fun i => by
    dsimp [m]
    have := hn i
    omega
  have hm_cast : ∀ i, ((m i : ℕ) : ℤ) = n i := fun i => by
    dsimp [m]
    have := hn i
    omega
  have hm_lt : ∀ i j : Fin k, i < j → m i < m j := fun i j hij => by
    have := hn' i j hij
    have hi := hn i
    have hj := hn j
    dsimp [m]
    omega
  have hzpoly_nat : zpoly z = 1 + ∑ i : Fin k, z ^ (m i) := by
    rw [hzpoly]
    simp_rw [← hm_cast, zpow_natCast]
  let i0 : Fin k := ⟨0, hk⟩
  let ilast : Fin k := ⟨k - 1, by omega⟩
  let N : ℕ := m ilast
  have hm_le_N : ∀ i : Fin k, m i ≤ N := by
    intro i
    by_cases hi : i = ilast
    · rw [hi]
    · have hlt : i < ilast := Fin.lt_def.mpr (by
        have := i.isLt
        change i.val < k - 1
        have hne : i.val ≠ k - 1 := fun h => hi (Fin.ext h)
        omega)
      exact (hm_lt i ilast hlt).le
  by_cases h0 : 2 ≤ m i0
  · have h_all_ge2 : ∀ i : Fin k, 2 ≤ m i := by
      intro i
      by_cases hi : i = i0
      · rw [hi]; exact h0
      · have hlt : i0 < i := Fin.lt_def.mpr (by
          change 0 < i.val
          have hne : i.val ≠ 0 := fun h => hi (Fin.ext h)
          omega)
        have := hm_lt i0 i hlt
        omega
    have hsum_lt : ‖∑ i : Fin k, z ^ (m i)‖ < 1 := by
      calc ‖∑ i : Fin k, z ^ (m i)‖
          ≤ ∑ i : Fin k, ‖z ^ (m i)‖ := norm_sum_le _ _
        _ = ∑ i : Fin k, r ^ (m i) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [norm_pow]
        _ ≤ ∑ j ∈ Finset.Ico 2 (N + 2), r ^ j := by
            have hinj : Function.Injective m := fun i j hij => by
              by_contra hne
              rcases lt_trichotomy i j with h | h | h
              · exact (hm_lt i j h).ne hij
              · exact hne h
              · exact (hm_lt j i h).ne hij.symm
            rw [← Finset.sum_image (f := fun j => r ^ j) (s := Finset.univ) (fun i _ j _ hij => hinj hij)]
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro j hj
              rw [Finset.mem_image] at hj
              obtain ⟨i, _, rfl⟩ := hj
              exact Finset.mem_Ico.mpr ⟨h_all_ge2 i, by have := hm_le_N i; omega⟩
            · intro j _ _
              exact pow_nonneg hr0 j
        _ < 1 := hgeom_bound N
    rw [hzpoly_nat]
    intro heq
    have hnorm : ‖(1 : ℂ)‖ = ‖-(∑ i : Fin k, z ^ (m i))‖ := by
      congr 1
      linear_combination heq
    rw [norm_one, norm_neg] at hnorm
    linarith
  · have hm0_eq1 : m i0 = 1 := by have := hm_pos i0; omega
    have h1leN : 1 ≤ N := hm_pos ilast
    let a : ℕ → ℂ := fun j => if j = 0 ∨ ∃ i : Fin k, m i = j then 1 else 0
    have ha0 : a 0 = 1 := by simp [a]
    have ha1 : a 1 = 1 := by
      simp only [a]
      rw [if_pos (Or.inr ⟨i0, hm0_eq1⟩)]
    have ha_gt : ∀ j, N < j → a j = 0 := by
      intro j hj
      simp only [a]
      rw [if_neg]
      rintro (rfl | ⟨i, rfl⟩)
      · omega
      · exact absurd (hm_le_N i) (by omega)
    have hzpoly_a : zpoly z = ∑ j ∈ Finset.range (N + 1), a j * z ^ j := by
      rw [hzpoly_nat]
      have h_split : ∑ j ∈ Finset.range (N + 1), a j * z ^ j =
          1 + ∑ j ∈ Finset.Ico 1 (N + 1), a j * z ^ j := by
        rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < N + 1)]
        simp [ha0]
      rw [h_split]
      congr 1
      have hinj : Function.Injective m := fun i j hij => by
        by_contra hne
        rcases lt_trichotomy i j with h | h | h
        · exact (hm_lt i j h).ne hij
        · exact hne h
        · exact (hm_lt j i h).ne hij.symm
      symm
      calc ∑ j ∈ Finset.Ico 1 (N + 1), a j * z ^ j
          = ∑ j ∈ Finset.Ico 1 (N + 1), (if ∃ i : Fin k, m i = j then z ^ j else 0) := by
            refine Finset.sum_congr rfl fun j hj => ?_
            rw [Finset.mem_Ico] at hj
            dsimp only [a]
            split_ifs with h1 h2 h2
            · rcases h1 with rfl | h1
              · omega
              · exact one_mul _
            · rcases h1 with rfl | h1
              · omega
              · contradiction
            · exfalso; exact h1 (Or.inr h2)
            · exact zero_mul _
        _ = ∑ j ∈ Finset.image m Finset.univ, z ^ j := by
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ => rfl
            ext j
            simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_image, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨_, h⟩; exact h
            · rintro ⟨i, rfl⟩; exact ⟨⟨hm_pos i, by have := hm_le_N i; omega⟩, i, rfl⟩
        _ = ∑ i : Fin k, z ^ (m i) := by
            rw [Finset.sum_image (fun i _ j _ hij => hinj hij)]
    have hmul1z : (1 - z) * zpoly z = 1 + ∑ j ∈ Finset.Ico 2 (N + 2), (a j - a (j - 1)) * z ^ j := by
      rw [hzpoly_a, sub_mul, one_mul]
      have hshift : z * ∑ j ∈ Finset.range (N + 1), a j * z ^ j =
          ∑ j ∈ Finset.Ico 1 (N + 2), a (j - 1) * z ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
        · intro j hj; rw [Finset.mem_range] at hj; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
        · intro j₁ _ j₂ _ h; omega
        · intro j hj; rw [Finset.mem_Ico] at hj; exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
        · intro j _; simp [pow_succ]; ring
      rw [hshift]
      have h1 : ∑ j ∈ Finset.range (N + 1), a j * z ^ j =
          a 0 * z ^ 0 + a 1 * z ^ 1 + ∑ j ∈ Finset.Ico 2 (N + 1), a j * z ^ j := by
        rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < N + 1),
          Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < N + 1)]
        ring
      have h2 : ∑ j ∈ Finset.Ico 1 (N + 2), a (j - 1) * z ^ j =
          a 0 * z ^ 1 + ∑ j ∈ Finset.Ico 2 (N + 2), a (j - 1) * z ^ j := by
        rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < N + 2)]
      have h3 : ∑ j ∈ Finset.Ico 2 (N + 1), a j * z ^ j =
          ∑ j ∈ Finset.Ico 2 (N + 2), a j * z ^ j := by
        rw [Finset.sum_Ico_succ_top (by omega : 2 ≤ N + 1)]
        rw [ha_gt (N + 1) (by omega), zero_mul, add_zero]
      rw [h1, h2, h3, ha0, ha1]
      have hsub : ∑ j ∈ Finset.Ico 2 (N + 2), a j * z ^ j - ∑ j ∈ Finset.Ico 2 (N + 2), a (j - 1) * z ^ j =
          ∑ j ∈ Finset.Ico 2 (N + 2), (a j - a (j - 1)) * z ^ j := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      linear_combination hsub
    have hdiff_norm : ∀ j, ‖a j - a (j - 1)‖ ≤ 1 := by
      intro j
      dsimp only [a]
      split_ifs <;> simp [norm_one]
    have hsum_lt : ‖∑ j ∈ Finset.Ico 2 (N + 2), (a j - a (j - 1)) * z ^ j‖ < 1 := by
      calc ‖∑ j ∈ Finset.Ico 2 (N + 2), (a j - a (j - 1)) * z ^ j‖
          ≤ ∑ j ∈ Finset.Ico 2 (N + 2), ‖(a j - a (j - 1)) * z ^ j‖ := norm_sum_le _ _
        _ = ∑ j ∈ Finset.Ico 2 (N + 2), ‖a j - a (j - 1)‖ * r ^ j := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [norm_mul, norm_pow]
        _ ≤ ∑ j ∈ Finset.Ico 2 (N + 2), 1 * r ^ j := by
            refine Finset.sum_le_sum fun j _ => ?_
            exact mul_le_mul_of_nonneg_right (hdiff_norm j) (pow_nonneg hr0 j)
        _ = ∑ j ∈ Finset.Ico 2 (N + 2), r ^ j := by simp
        _ < 1 := hgeom_bound N
    intro heq
    rw [heq, mul_zero] at hmul1z
    have hnorm : ‖(1 : ℂ)‖ = ‖-(∑ j ∈ Finset.Ico 2 (N + 2), (a j - a (j - 1)) * z ^ j)‖ := by
      congr 1
      linear_combination -hmul1z
    rw [norm_one, norm_neg] at hnorm
    linarith

end Thsis.Unit94

