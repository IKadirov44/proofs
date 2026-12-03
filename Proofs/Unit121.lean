import Statements.PutnamBench.Putnam1978B3

open Set Real Filter Topology Polynomial
open PutnamBench

namespace Thsis.Unit121

/-- Unit 121: PutnamBench.putnam_1978_b3 (Putnam 1978 B3). Prove exactly this statement; do not change it. -/
theorem proof (P : ℕ+ → Polynomial ℝ)
(hP1 : P 1 = 1 + X)
(hP2 : P 2 = 1 + 2 * X)
(hPodd : ∀ n, P (2 * n + 1) = P (2 * n) + C ((n : ℝ) + 1) * X * P (2 * n - 1))
(hPeven : ∀ n, P (2 * n + 2) = P (2 * n + 1) + C ((n : ℝ) + 1) * X * P (2 * n))
(a : ℕ+ → ℝ)
(haroot : ∀ n, (P n).eval (a n) = 0)
(haub : ∀ n, ∀ x, (P n).eval x = 0 → x ≤ a n)
: (StrictMono a ∧ Tendsto a atTop (𝓝 0)) := by
  have h_sub1 : ∀ x : ℕ+, 2 ≤ (x : ℕ) → ((x - 1 : ℕ+) : ℕ) = (x : ℕ) - 1 := fun x hx => by
    rw [PNat.sub_coe, if_pos (by exact_mod_cast (by omega : 1 < (x : ℕ)))]
    simp
  have hP_rec : ∀ k : ℕ+, 2 ≤ (k : ℕ) →
      ∃ c : ℝ, 0 < c ∧ P (k + 1) = P k + C c * X * P (k - 1) := by
    intro k hk
    rcases Nat.even_or_odd (k : ℕ) with ⟨m, hm⟩ | ⟨m, hm⟩
    · have hm_pos : 0 < m := by omega
      let m' : ℕ+ := ⟨m, hm_pos⟩
      have hk_eq : k = 2 * m' := PNat.eq (by rw [PNat.mul_coe]; dsimp [m']; omega)
      have hk1_eq : k + 1 = 2 * m' + 1 := by rw [hk_eq]
      have hkm1_eq : k - 1 = 2 * m' - 1 := by rw [hk_eq]
      refine ⟨(m' : ℝ) + 1, by positivity, ?_⟩
      rw [hk1_eq, hkm1_eq, hk_eq]
      exact hPodd m'
    · have hm_pos : 0 < m := by omega
      let m' : ℕ+ := ⟨m, hm_pos⟩
      have hk_eq : k = 2 * m' + 1 := PNat.eq (by rw [PNat.add_coe, PNat.mul_coe]; dsimp [m']; omega)
      have hk1_eq : k + 1 = 2 * m' + 2 := PNat.eq (by
        rw [PNat.add_coe, PNat.add_coe, PNat.mul_coe]; dsimp [m']; omega)
      have hkm1_eq : k - 1 = 2 * m' := PNat.eq (by
        rw [h_sub1 k hk, PNat.mul_coe]; dsimp [m']; omega)
      refine ⟨(m' : ℝ) + 1, by positivity, ?_⟩
      rw [hk1_eq, hkm1_eq, hk_eq]
      exact hPeven m'
  have hP_nonneg_pos : ∀ (k : ℕ) (hk : 1 ≤ k) (x : ℝ), 0 ≤ x →
      0 < (P ⟨k, hk⟩).eval x := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk x hx
      rcases eq_or_lt_of_le hk with rfl | hk2
      · change 0 < (P 1).eval x
        rw [hP1]
        simp only [eval_add, eval_one, eval_X]
        linarith
      · have hk2' : 2 ≤ k := hk2
        rcases eq_or_lt_of_le hk2' with rfl | hk3
        · change 0 < (P 2).eval x
          rw [hP2]
          simp only [eval_add, eval_one, eval_mul, eval_ofNat, eval_X]
          linarith
        · have hm1 : 1 ≤ k - 1 := by omega
          let km1 : ℕ+ := ⟨k - 1, hm1⟩
          have hm2 : 2 ≤ (km1 : ℕ) := by dsimp [km1]; omega
          obtain ⟨c, hc_pos, hc_eq⟩ := hP_rec km1 hm2
          have h_idx1 : (⟨k, hk⟩ : ℕ+) = km1 + (1 : ℕ+) := PNat.eq (by rw [PNat.add_coe]; dsimp [km1]; omega)
          have h_idx0 : km1 - 1 = (⟨k - 2, by omega⟩ : ℕ+) :=
            PNat.eq (by rw [h_sub1 km1 hm2]; dsimp [km1]; omega)
          rw [h_idx1, hc_eq, h_idx0]
          simp only [eval_add, eval_mul, eval_C, eval_X]
          have h1 := ih (k - 1) (by omega) hm1 x hx
          have h2 := ih (k - 2) (by omega) (by omega) x hx
          nlinarith [mul_nonneg (mul_nonneg hc_pos.le hx) h2.le]
  have ha_neg : ∀ n : ℕ+, a n < 0 := by
    intro n
    by_contra h_ge
    push Not at h_ge
    have h_pos := hP_nonneg_pos n.val n.pos (a n) h_ge
    have h_n : (⟨n.val, n.pos⟩ : ℕ+) = n := PNat.eq rfl
    rw [h_n, haroot n] at h_pos
    exact lt_irrefl 0 h_pos
  have hP_pos_gt : ∀ n : ℕ+, ∀ x : ℝ, a n < x → 0 < (P n).eval x := by
    intro n x hx
    by_cases hx0 : 0 ≤ x
    · have h_pos := hP_nonneg_pos n.val n.pos x hx0
      have h_n : (⟨n.val, n.pos⟩ : ℕ+) = n := PNat.eq rfl
      rwa [h_n] at h_pos
    · push Not at hx0
      by_contra h_le
      push Not at h_le
      have h0 : 0 < (P n).eval 0 := by
        have h_pos := hP_nonneg_pos n.val n.pos 0 le_rfl
        have h_n : (⟨n.val, n.pos⟩ : ℕ+) = n := PNat.eq rfl
        rwa [h_n] at h_pos
      have h_ivt := intermediate_value_Icc hx0.le (P n).continuous.continuousOn
      have h_mem : (0 : ℝ) ∈ Set.Icc ((P n).eval x) ((P n).eval 0) := ⟨h_le, h0.le⟩
      obtain ⟨r, hr_mem, hr_eval⟩ := h_ivt h_mem
      have hr_le := haub n r hr_eval
      linarith [hr_mem.1]
  have ha_succ : ∀ k : ℕ, 1 ≤ k → ∀ hk : 1 ≤ k, a ⟨k, hk⟩ < a (⟨k, hk⟩ + 1) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk _
      rcases eq_or_lt_of_le hk with rfl | hk2
      · change a 1 < a 2
        have ha1 : a 1 = -1 := by
          have h1 := haroot 1
          rw [hP1] at h1
          simp only [eval_add, eval_one, eval_X] at h1
          linarith
        have ha2 : (-1 / 2 : ℝ) ≤ a 2 := by
          apply haub 2 (-1 / 2)
          rw [hP2]
          simp only [eval_add, eval_one, eval_mul, eval_ofNat, eval_X]
          norm_num
        linarith
      · let k' : ℕ+ := ⟨k, hk⟩
        obtain ⟨c, hc_pos, hc_eq⟩ := hP_rec k' hk2
        have h_km1 : a (k' - 1) < a k' := by
          have hk1_le : 1 ≤ k - 1 := by omega
          let km1 : ℕ+ := ⟨k - 1, hk1_le⟩
          have h_eq1 : k' - 1 = km1 := PNat.eq (by
            rw [h_sub1 k' hk2]; simp [k', km1])
          have h_eq2 : k' = km1 + (1 : ℕ+) := PNat.eq (by rw [PNat.add_coe]; dsimp [k', km1]; omega)
          rw [h_eq1, h_eq2]
          exact ih (k - 1) (by omega) hk1_le hk1_le
        have h_eval_km1 : 0 < (P (k' - 1)).eval (a k') := hP_pos_gt (k' - 1) (a k') h_km1
        have h_eval_k1 : (P (k' + 1)).eval (a k') < 0 := by
          rw [hc_eq]
          simp only [eval_add, eval_mul, eval_C, eval_X, haroot k', zero_add]
          exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hc_pos (ha_neg k')) h_eval_km1
        have h_eval_0 : 0 < (P (k' + 1)).eval 0 := by
          let kp1 : ℕ+ := k' + 1
          have h_pos := hP_nonneg_pos kp1.val kp1.pos 0 le_rfl
          have h_n : (⟨kp1.val, kp1.pos⟩ : ℕ+) = kp1 := PNat.eq rfl
          rwa [h_n] at h_pos
        have h_ivt := intermediate_value_Icc (ha_neg k').le (P (k' + 1)).continuous.continuousOn
        obtain ⟨r, hr_mem, hr_eval⟩ := h_ivt ⟨h_eval_k1.le, h_eval_0.le⟩
        have hr_ne : r ≠ a k' := by
          intro h_eq
          rw [h_eq] at hr_eval
          linarith
        have hr_gt : a k' < r := lt_of_le_of_ne hr_mem.1 hr_ne.symm
        exact lt_of_lt_of_le hr_gt (haub (k' + 1) r hr_eval)
  have h_strict_mono : StrictMono a := by
    let a' : ℕ → ℝ := fun k => a ⟨k + 1, Nat.succ_pos k⟩
    have ha'_mono : StrictMono a' := by
      apply strictMono_nat_of_lt_succ
      intro k
      dsimp [a']
      have h_eq : (⟨k + 1, Nat.succ_pos k⟩ : ℕ+) + 1 = ⟨k + 1 + 1, Nat.succ_pos _⟩ :=
        PNat.eq rfl
      rw [← h_eq]
      exact ha_succ (k + 1) (Nat.succ_pos k) (Nat.succ_pos k)
    intro i j hij
    have hi := i.pos
    have hj := j.pos
    have h_lt : (i : ℕ) - 1 < (j : ℕ) - 1 := by
      have : (i : ℕ) < (j : ℕ) := hij
      omega
    have hi_eq : i = ⟨(i : ℕ) - 1 + 1, Nat.succ_pos _⟩ := PNat.eq (by simp; omega)
    have hj_eq : j = ⟨(j : ℕ) - 1 + 1, Nat.succ_pos _⟩ := PNat.eq (by simp; omega)
    rw [hi_eq, hj_eq]
    exact ha'_mono h_lt
  refine ⟨h_strict_mono, ?_⟩
  have h_bdd : BddAbove (Set.range a) := ⟨0, by rintro _ ⟨n, rfl⟩; exact (ha_neg n).le⟩
  let L : ℝ := ⨆ n : ℕ+, a n
  have h_tend : Tendsto a atTop (𝓝 L) := tendsto_atTop_ciSup h_strict_mono.monotone h_bdd
  have hL_le : L ≤ 0 := ciSup_le fun n => (ha_neg n).le
  by_cases hL0 : L = 0
  · rwa [hL0] at h_tend
  · exfalso
    have hL_neg : L < 0 := lt_of_le_of_ne hL_le hL0
    have h_a_lt_L : ∀ n : ℕ+, a n < L := fun n =>
      lt_of_lt_of_le (h_strict_mono (by change (n : ℕ) < (n : ℕ) + 1; omega : n < n + 1))
        (le_ciSup h_bdd (n + 1))
    have hP_L_pos : ∀ n : ℕ+, 0 < (P n).eval L := fun n => hP_pos_gt n L (h_a_lt_L n)
    have hP_L_dec : ∀ k : ℕ+, (P (k + 1)).eval L < (P k).eval L := by
      intro k
      by_cases hk1 : k = 1
      · subst hk1
        change (P 2).eval L < (P 1).eval L
        rw [hP1, hP2]
        simp only [eval_add, eval_one, eval_mul, eval_ofNat, eval_X]
        linarith
      · have hk2 : 2 ≤ (k : ℕ) := by
          have := k.pos
          have : (k : ℕ) ≠ 1 := fun h => hk1 (PNat.eq h)
          omega
        obtain ⟨c, hc_pos, hc_eq⟩ := hP_rec k hk2
        rw [hc_eq]
        simp only [eval_add, eval_mul, eval_C, eval_X]
        have h_neg_term : c * L * (P (k - 1)).eval L < 0 :=
          mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hc_pos hL_neg) (hP_L_pos (k - 1))
        linarith
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / (-L))
    let m' : ℕ+ := ⟨m + 1, Nat.succ_pos m⟩
    have h_odd := hPodd m'
    have h_eval_odd : (P (2 * m' + 1)).eval L =
        (P (2 * m')).eval L + ((m' : ℝ) + 1) * L * (P (2 * m' - 1)).eval L := by
      rw [h_odd]
      simp [eval_add, eval_mul, eval_X]
    have h_dec_m : (P (2 * m')).eval L < (P (2 * m' - 1)).eval L := by
      have h_eq : (2 * m' - 1) + 1 = 2 * m' := PNat.eq (by
        rw [PNat.add_coe, h_sub1 (2 * m') (by rw [PNat.mul_coe]; dsimp [m']; omega), PNat.mul_coe]
        dsimp [m']; omega)
      rw [← h_eq]
      exact hP_L_dec (2 * m' - 1)
    have hm_neg : ((m' : ℝ) + 1) * L < 0 := mul_neg_of_pos_of_neg (by positivity) hL_neg
    have h_ineq : (P (2 * m' + 1)).eval L <
        (1 + ((m' : ℝ) + 1) * L) * (P (2 * m')).eval L := by
      rw [h_eval_odd]
      nlinarith
    have h_neg_factor : 1 + ((m' : ℝ) + 1) * L < 0 := by
      have hm_gt : 1 / (-L) < (m' : ℝ) := by
        have : (m : ℝ) < (m' : ℝ) := by simp [m']
        linarith
      have h_mul := (div_lt_iff₀ (neg_pos.mpr hL_neg)).mp hm_gt
      linarith
    have h_neg_rhs : (1 + ((m' : ℝ) + 1) * L) * (P (2 * m')).eval L < 0 :=
      mul_neg_of_neg_of_pos h_neg_factor (hP_L_pos (2 * m'))
    linarith [hP_L_pos (2 * m' + 1)]

end Thsis.Unit121

