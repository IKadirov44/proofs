import Statements.PutnamBench.Putnam1971A6

open Set MvPolynomial
open PutnamBench

namespace Thsis.Unit82

private def fwdDiff : ℕ → (ℝ → ℝ) → (ℝ → ℝ)
  | 0, g, x => g x
  | m + 1, g, x => fwdDiff m g (x + 1) - fwdDiff m g x

private lemma fwdDiff_succ_eq (m : ℕ) (g : ℝ → ℝ) (x : ℝ) :
    fwdDiff (m + 1) g x = fwdDiff m (fun t => g (t + 1) - g t) x := by
  induction m generalizing g x with
  | zero => rfl
  | succ m ih =>
    conv_lhs => unfold fwdDiff
    rw [ih g (x + 1), ih g x]
    rfl

private lemma fwdDiff_int {g : ℝ → ℝ} (hg : ∀ n : ℕ, 1 ≤ n → ∃ z : ℤ, g n = z)
    (m n : ℕ) (hn : 1 ≤ n) : ∃ z : ℤ, fwdDiff m g n = z := by
  induction m generalizing n with
  | zero => exact hg n hn
  | succ m ih =>
    obtain ⟨z1, hz1⟩ := ih (n + 1) (by omega)
    obtain ⟨z2, hz2⟩ := ih n hn
    refine ⟨z1 - z2, ?_⟩
    simp only [fwdDiff, Nat.cast_add, Nat.cast_one] at *
    rw [hz1, hz2]
    push_cast
    ring

private lemma fwdDiff_mvt (m : ℕ) (f : ℕ → ℝ → ℝ)
    (hf : ∀ j < m, ∀ t : ℝ, 0 < t → HasDerivAt (f j) (f (j + 1) t) t)
    (x : ℝ) (hx : 0 < x) :
    ∃ ξ : ℝ, x ≤ ξ ∧ ξ ≤ x + m ∧ fwdDiff m (f 0) x = f m ξ := by
  induction m generalizing f x with
  | zero =>
    exact ⟨x, le_rfl, by simp, rfl⟩
  | succ m ih =>
    let f' : ℕ → ℝ → ℝ := fun j t => f j (t + 1) - f j t
    have hf' : ∀ j < m, ∀ t : ℝ, 0 < t → HasDerivAt (f' j) (f' (j + 1) t) t := by
      intro j hj t ht
      have h1 : HasDerivAt (fun s => f j (s + 1)) (f (j + 1) (t + 1)) t :=
        (hf j (by omega) (t + 1) (by linarith)).comp_add_const t 1
      have h2 : HasDerivAt (f j) (f (j + 1) t) t := hf j (by omega) t ht
      exact h1.sub h2
    obtain ⟨ξ₁, hξ₁_lo, hξ₁_hi, hξ₁_eq⟩ := ih f' hf' x hx
    rw [fwdDiff_succ_eq]
    have hξ₁_pos : 0 < ξ₁ := by linarith
    have hcont : ContinuousOn (f m) (Set.Icc ξ₁ (ξ₁ + 1)) := by
      intro t ht
      exact (hf m (Nat.lt_succ_self m) t (by linarith [ht.1])).continuousAt.continuousWithinAt
    have hderiv : ∀ t ∈ Set.Ioo ξ₁ (ξ₁ + 1), HasDerivAt (f m) (f (m + 1) t) t :=
      fun t ht => hf m (Nat.lt_succ_self m) t (by linarith [ht.1])
    obtain ⟨ξ₂, ⟨hξ₂_lo, hξ₂_hi⟩, hξ₂_eq⟩ :=
      exists_hasDerivAt_eq_slope (f m) (f (m + 1)) (by linarith : ξ₁ < ξ₁ + 1) hcont hderiv
    refine ⟨ξ₂, by linarith, by push_cast; linarith, ?_⟩
    rw [hξ₁_eq]
    dsimp [f']
    rw [hξ₂_eq]
    simp

/-- Unit 82: PutnamBench.putnam_1971_a6 (Putnam 1971 A6). Prove exactly this statement; do not change it. -/
theorem proof (c : ℝ)
(hc : ∀ n : ℤ, n > 0 → ∃ m : ℤ, (n : ℝ)^c = m)
: ∃ m : ℤ, m ≥ 0 ∧ c = m := by
  have hc_nonneg : 0 ≤ c := by
    by_contra hneg
    push Not at hneg
    obtain ⟨m, hm⟩ := hc 2 (by omega)
    norm_num at hm
    have hpos : (0 : ℝ) < (2 : ℝ) ^ c := Real.rpow_pos_of_pos (by norm_num) c
    have hm_pos : (1 : ℤ) ≤ m := by
      have : (0 : ℝ) < (m : ℝ) := hm ▸ hpos
      have : (0 : ℤ) < m := Int.cast_pos.mp this
      omega
    have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ c := by
      rw [hm]
      exact_mod_cast hm_pos
    have hlt1 : (2 : ℝ) ^ c < 1 := by
      simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hneg
    linarith
  obtain ⟨k, hk⟩ := exists_nat_gt c
  let P : ℝ := ∏ i ∈ Finset.range k, (c - (i : ℝ))
  by_cases hP : P = 0
  · dsimp [P] at hP
    rw [Finset.prod_eq_zero_iff] at hP
    obtain ⟨i, _, hi⟩ := hP
    refine ⟨(i : ℤ), by omega, ?_⟩
    have : c = (i : ℝ) := sub_eq_zero.mp hi
    simpa using this
  · exfalso
    let f : ℕ → ℝ → ℝ := fun j x => (∏ i ∈ Finset.range j, (c - (i : ℝ))) * x ^ (c - (j : ℝ))
    have hf_deriv : ∀ j : ℕ, ∀ t : ℝ, 0 < t → HasDerivAt (f j) (f (j + 1) t) t := by
      intro j t ht
      dsimp [f]
      have hd := (Real.hasDerivAt_rpow_const (Or.inl ht.ne') (p := c - (j : ℝ))).const_mul
        (∏ i ∈ Finset.range j, (c - (i : ℝ)))
      refine hd.congr_deriv ?_
      rw [Finset.prod_range_succ, show c - (j : ℝ) - 1 = c - ((j + 1 : ℕ) : ℝ) by push_cast; ring]
      ring
    have hg_int : ∀ n : ℕ, 1 ≤ n → ∃ z : ℤ, f 0 (n : ℝ) = z := by
      intro n hn
      dsimp [f]
      simp only [one_mul, Nat.cast_zero, sub_zero]
      obtain ⟨m, hm⟩ := hc (n : ℤ) (by omega)
      exact ⟨m, by simpa using hm⟩
    have hkc : 0 < (k : ℝ) - c := sub_pos.mpr hk
    obtain ⟨N, hN⟩ := exists_nat_gt ((|P| + 1) ^ (1 / ((k : ℝ) - c)))
    let n : ℕ := max N 1
    have hn1 : 1 ≤ n := le_max_right N 1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn_gt : (|P| + 1) ^ (1 / ((k : ℝ) - c)) < (n : ℝ) :=
      lt_of_lt_of_le hN (by exact_mod_cast le_max_left N 1)
    have hpow_gt : |P| + 1 < (n : ℝ) ^ ((k : ℝ) - c) := by
      have h1 : ((|P| + 1 : ℝ) ^ (1 / ((k : ℝ) - c))) ^ ((k : ℝ) - c) <
          (n : ℝ) ^ ((k : ℝ) - c) :=
        Real.rpow_lt_rpow (by positivity) hn_gt hkc
      rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hkc.ne', Real.rpow_one] at h1
    obtain ⟨z, hz⟩ := fwdDiff_int hg_int k n hn1
    obtain ⟨ξ, hξ_lo, _, hξ_eq⟩ :=
      fwdDiff_mvt k f (fun j _ t ht => hf_deriv j t ht) (n : ℝ) hn_pos
    have hξ_pos : 0 < ξ := by linarith
    have hfk_abs : |f k ξ| < 1 := by
      dsimp [f]
      change |P * ξ ^ (c - (k : ℝ))| < 1
      rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hξ_pos _)]
      have hle_rpow : ξ ^ (c - (k : ℝ)) ≤ (n : ℝ) ^ (c - (k : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hn_pos hξ_lo (by linarith)
      have hn_inv : (n : ℝ) ^ (c - (k : ℝ)) = ((n : ℝ) ^ ((k : ℝ) - c))⁻¹ := by
        rw [← Real.rpow_neg hn_pos.le]
        ring_nf
      have hinv_lt : ((n : ℝ) ^ ((k : ℝ) - c))⁻¹ < (|P| + 1)⁻¹ :=
        inv_strictAnti₀ (by positivity) hpow_gt
      have h1 : |P| * ξ ^ (c - (k : ℝ)) ≤ |P| * (n : ℝ) ^ (c - (k : ℝ)) :=
        mul_le_mul_of_nonneg_left hle_rpow (abs_nonneg P)
      have h2 : |P| * (n : ℝ) ^ (c - (k : ℝ)) < |P| * (|P| + 1)⁻¹ := by
        rw [hn_inv]
        by_cases hP0 : |P| = 0
        · exfalso; exact hP (abs_eq_zero.mp hP0)
        · exact mul_lt_mul_of_pos_left hinv_lt (lt_of_le_of_ne (abs_nonneg P) (Ne.symm hP0))
      have h3 : |P| * (|P| + 1)⁻¹ < 1 := by
        rw [← div_eq_mul_inv, div_lt_one (by positivity)]
        linarith
      linarith
    have hz0 : z = 0 := by
      have hlt1 : |(z : ℝ)| < 1 := by
        rw [← hz, hξ_eq]
        exact hfk_abs
      rcases abs_lt.mp (by exact_mod_cast hlt1 : |z| < 1) with ⟨hlo, hhi⟩
      omega
    have hfk0 : f k ξ = 0 := by
      rw [← hξ_eq, hz, hz0, Int.cast_zero]
    dsimp [f] at hfk0
    rcases mul_eq_zero.mp hfk0 with hP0 | hrpow0
    · exact hP hP0
    · exact (Real.rpow_pos_of_pos hξ_pos _).ne' hrpow0

end Thsis.Unit82
