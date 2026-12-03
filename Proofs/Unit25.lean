import Statements.PutnamBench.Putnam1965A2

open EuclideanGeometry
open PutnamBench

namespace Thsis.Unit25

/-- Unit 25: PutnamBench.putnam_1965_a2 (Putnam 1965 A2). Prove exactly this statement; do not change it. -/
theorem proof : ∀ n > 0, ∑ r ∈ Finset.Icc 0 ((n - 1)/2), ((n - 2*r) * Nat.choose n r / (n : ℚ))^2 = (Nat.choose (2*n - 2) (n - 1))/(n : ℚ) := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hm_eq : 2 * (m + 1) - 2 = 2 * m := by omega
  have hm_sub : m + 1 - 1 = m := by omega
  rw [hm_eq, hm_sub]
  let f : ℕ → ℚ := fun r => (((m + 1 : ℚ) - 2 * (r : ℚ)) * (Nat.choose (m + 1) r : ℚ) / (m + 1 : ℚ)) ^ 2
  have hlhs_eq : ∑ r ∈ Finset.Icc 0 (m / 2), (((m.succ : ℚ) - 2 * (r : ℚ)) * (Nat.choose m.succ r : ℚ) / (m.succ : ℚ)) ^ 2 =
      ∑ r ∈ Finset.Icc 0 (m / 2), f r := by
    apply Finset.sum_congr rfl
    intro r _
    dsimp [f]
    push_cast
    rfl
  rw [hlhs_eq]
  have hf_symm : ∀ r ≤ m + 1, f (m + 1 - r) = f r := by
    intro r hr
    dsimp [f]
    rw [Nat.choose_symm hr, Nat.cast_sub hr]
    push_cast
    ring
  have hdouble : 2 * ∑ r ∈ Finset.Icc 0 (m / 2), f r = ∑ r ∈ Finset.range (m + 2), f r := by
    have hsplit : ∑ r ∈ Finset.range (m + 2), f r =
        ∑ r ∈ Finset.Icc 0 (m / 2), f r + ∑ r ∈ Finset.Icc (m / 2 + 1) (m + 1), f r := by
      have hdisj : Disjoint (Finset.Icc 0 (m / 2)) (Finset.Icc (m / 2 + 1) (m + 1)) := by
        rw [Finset.disjoint_left]
        intro r h1 h2
        rw [Finset.mem_Icc] at h1 h2
        omega
      have hunion : Finset.Icc 0 (m / 2) ∪ Finset.Icc (m / 2 + 1) (m + 1) = Finset.range (m + 2) := by
        ext r
        simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_range]
        omega
      rw [← Finset.sum_union hdisj, hunion]
    rw [hsplit]
    have hsecond : ∑ r ∈ Finset.Icc (m / 2 + 1) (m + 1), f r = ∑ r ∈ Finset.Icc 0 (m / 2), f r := by
      by_cases hpar : m % 2 = 0
      · -- m = 2k, n = 2k + 1, Icc 0 k <-> Icc (k+1) (2k+1)
        refine Finset.sum_bij (fun r _ => m + 1 - r) ?_ ?_ ?_ ?_
        · intro r hr
          rw [Finset.mem_Icc] at hr ⊢
          omega
        · intro r₁ hr₁ r₂ hr₂ heq
          rw [Finset.mem_Icc] at hr₁ hr₂
          omega
        · intro r hr
          rw [Finset.mem_Icc] at hr
          refine ⟨m + 1 - r, Finset.mem_Icc.mpr (by omega), by omega⟩
        · intro r hr
          rw [Finset.mem_Icc] at hr
          exact (hf_symm r (by omega)).symm
      · -- m = 2k + 1, n = 2k + 2, middle term r = k + 1 has f(k+1) = 0
        have hf_mid : f (m / 2 + 1) = 0 := by
          dsimp [f]
          have hzero : (m + 1 : ℚ) - 2 * ((m / 2 + 1 : ℕ) : ℚ) = 0 := by
            have : m + 1 = 2 * (m / 2 + 1) := by omega
            exact_mod_cast (by omega : (m + 1 : ℤ) - 2 * ((m / 2 + 1 : ℕ) : ℤ) = 0)
          rw [hzero]
          ring
        have hdrop : ∑ r ∈ Finset.Icc (m / 2 + 1) (m + 1), f r =
            f (m / 2 + 1) + ∑ r ∈ Finset.Icc (m / 2 + 2) (m + 1), f r := by
          have hmem : m / 2 + 1 ∈ Finset.Icc (m / 2 + 1) (m + 1) := Finset.mem_Icc.mpr (by omega)
          rw [← Finset.add_sum_erase _ _ hmem]
          congr 1
          apply Finset.sum_congr _ (fun _ _ => rfl)
          ext r
          simp only [Finset.mem_erase, Finset.mem_Icc]
          omega
        rw [hdrop, hf_mid, zero_add]
        refine Finset.sum_bij (fun r _ => m + 1 - r) ?_ ?_ ?_ ?_
        · intro r hr
          rw [Finset.mem_Icc] at hr ⊢
          omega
        · intro r₁ hr₁ r₂ hr₂ heq
          rw [Finset.mem_Icc] at hr₁ hr₂
          omega
        · intro r hr
          rw [Finset.mem_Icc] at hr
          refine ⟨m + 1 - r, Finset.mem_Icc.mpr (by omega), by omega⟩
        · intro r hr
          rw [Finset.mem_Icc] at hr
          exact (hf_symm r (by omega)).symm
    linarith
  let c : ℕ → ℚ := fun r => (Nat.choose m r : ℚ)
  have hf_diff : ∀ r : ℕ, r ≤ m + 1 →
      f r = (if r = 0 then c 0 else c r - c (r - 1)) ^ 2 := by
    intro r hr
    dsimp [f, c]
    have hm1_ne : (m + 1 : ℚ) ≠ 0 := by positivity
    cases r with
    | zero =>
      simp [hm1_ne]
    | succ k =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      have hrec : Nat.choose (m + 1) (k + 1) = Nat.choose m k + Nat.choose m (k + 1) :=
        Nat.choose_succ_succ m k
      have hmul : Nat.choose m k * (m - k) = Nat.choose m (k + 1) * (k + 1) :=
        (Nat.choose_succ_right_eq m k).symm
      have h1 : (m + 1) * Nat.choose m (k + 1) = (m - k) * Nat.choose (m + 1) (k + 1) := by
        have hkm : k ≤ m := by omega
        have hsplit : m + 1 = (m - k) + (k + 1) := by omega
        rw [hrec, hsplit]
        nlinarith
      have h2 : (m + 1) * Nat.choose m k = (k + 1) * Nat.choose (m + 1) (k + 1) := by
        have hkm : k ≤ m := by omega
        have hsplit : m + 1 = (m - k) + (k + 1) := by omega
        rw [hrec, hsplit]
        nlinarith
      have h1q : ((m + 1 : ℚ)) * (Nat.choose m (k + 1) : ℚ) = ((m : ℚ) - (k : ℚ)) * (Nat.choose (m + 1) (k + 1) : ℚ) := by
        have hle : k ≤ m := by omega
        have : ((m + 1 : ℕ) : ℚ) * (Nat.choose m (k + 1) : ℚ) = ((m - k : ℕ) : ℚ) * (Nat.choose (m + 1) (k + 1) : ℚ) := by
          exact_mod_cast h1
        rw [Nat.cast_sub hle] at this
        push_cast at this ⊢
        exact this
      have h2q : ((m + 1 : ℚ)) * (Nat.choose m k : ℚ) = ((k : ℚ) + 1) * (Nat.choose (m + 1) (k + 1) : ℚ) := by
        have : ((m + 1 : ℕ) : ℚ) * (Nat.choose m k : ℚ) = ((k + 1 : ℕ) : ℚ) * (Nat.choose (m + 1) (k + 1) : ℚ) := by
          exact_mod_cast h2
        push_cast at this ⊢
        exact this
      have hdiff_q : ((m + 1 : ℚ) - 2 * ((k + 1 : ℕ) : ℚ)) * (Nat.choose (m + 1) (k + 1) : ℚ) / (m + 1 : ℚ) =
          (Nat.choose m (k + 1) : ℚ) - (Nat.choose m k : ℚ) := by
        rw [div_eq_iff hm1_ne]
        push_cast
        linarith
      rw [hdiff_q]
  have hsum_expand : ∑ r ∈ Finset.range (m + 2), f r =
      2 * (∑ r ∈ Finset.range (m + 1), c r ^ 2) - 2 * (∑ r ∈ Finset.range m, c (r + 1) * c r) := by
    have h1 : ∑ r ∈ Finset.range (m + 2), f r =
        c 0 ^ 2 + ∑ k ∈ Finset.range (m + 1), (c (k + 1) - c k) ^ 2 := by
      rw [Finset.sum_range_succ']
      rw [hf_diff 0 (by omega)]
      simp only [↓reduceIte, add_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro k hk
      rw [hf_diff (k + 1) (by have := Finset.mem_range.mp hk; omega)]
      simp
    rw [h1]
    have hsq : ∑ k ∈ Finset.range (m + 1), (c (k + 1) - c k) ^ 2 =
        (∑ k ∈ Finset.range (m + 1), c (k + 1) ^ 2) + (∑ k ∈ Finset.range (m + 1), c k ^ 2) -
        2 * (∑ k ∈ Finset.range (m + 1), c (k + 1) * c k) := by
      have hterm : ∀ k, (c (k + 1) - c k) ^ 2 = c (k + 1) ^ 2 + c k ^ 2 - 2 * (c (k + 1) * c k) := fun k => by ring
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsq]
    have hcm1 : c (m + 1) = 0 := by
      dsimp [c]
      rw [Nat.choose_eq_zero_of_lt (by omega)]
      simp
    have hshift : c 0 ^ 2 + ∑ k ∈ Finset.range (m + 1), c (k + 1) ^ 2 =
        ∑ r ∈ Finset.range (m + 1), c r ^ 2 := by
      have h2 := Finset.sum_range_succ (fun r => c r ^ 2) (m + 1)
      have h3 := Finset.sum_range_succ' (fun r => c r ^ 2) (m + 1)
      rw [hcm1] at h2
      linarith
    have hcross : ∑ k ∈ Finset.range (m + 1), c (k + 1) * c k = ∑ k ∈ Finset.range m, c (k + 1) * c k := by
      rw [Finset.sum_range_succ, hcm1]
      ring
    linarith
  have hvand1 : ∑ r ∈ Finset.range (m + 1), c r ^ 2 = (Nat.choose (2 * m) m : ℚ) := by
    have hnat : ∑ r ∈ Finset.range (m + 1), Nat.choose m r ^ 2 = Nat.choose (2 * m) m := by
      have h := Nat.add_choose_eq m m m
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => m.choose i * m.choose j) m] at h
      rw [two_mul, h]
      apply Finset.sum_congr rfl
      intro r hr
      have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      rw [Nat.choose_symm hrm, sq]
    dsimp [c]
    exact_mod_cast hnat
  have hvand2 : ∑ r ∈ Finset.range m, c (r + 1) * c r =
      if m = 0 then 0 else (Nat.choose (2 * m) (m - 1) : ℚ) := by
    cases m with
    | zero => simp
    | succ k =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      have hnat : ∑ r ∈ Finset.range (k + 1), Nat.choose (k + 1) (r + 1) * Nat.choose (k + 1) r =
          Nat.choose (2 * (k + 1)) k := by
        have h := Nat.add_choose_eq (k + 1) (k + 1) k
        rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => (k + 1).choose i * (k + 1).choose j) k] at h
        rw [two_mul, h]
        apply Finset.sum_congr rfl
        intro r hr
        have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        have hsym : Nat.choose (k + 1) (k - r) = Nat.choose (k + 1) (r + 1) := by
          rw [← Nat.choose_symm (by omega : k - r ≤ k + 1)]
          congr 1; omega
        rw [hsym, mul_comm]
      dsimp [c]
      exact_mod_cast hnat
  have hcat : (Nat.choose (2 * m) m : ℚ) - (if m = 0 then 0 else (Nat.choose (2 * m) (m - 1) : ℚ)) =
      (Nat.choose (2 * m) m : ℚ) / ((m + 1 : ℕ) : ℚ) := by
    cases m with
    | zero => simp
    | succ k =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      have hne : ((k + 1 + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      rw [eq_div_iff hne]
      have hnat : (k + 1) * Nat.choose (2 * (k + 1)) (k + 1) = (k + 2) * Nat.choose (2 * (k + 1)) k := by
        have h := Nat.choose_succ_right_eq (2 * (k + 1)) k
        have hsub : 2 * (k + 1) - k = k + 2 := by omega
        rw [hsub] at h
        linarith
      have hq : ((k + 1 : ℕ) : ℚ) * (Nat.choose (2 * (k + 1)) (k + 1) : ℚ) =
          ((k + 2 : ℕ) : ℚ) * (Nat.choose (2 * (k + 1)) k : ℚ) := by exact_mod_cast hnat
      push_cast at hq ⊢
      linarith
  linarith

end Thsis.Unit25

