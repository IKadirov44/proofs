import Statements.PutnamBench.Putnam1972B1

open EuclideanGeometry Filter Topology Set MeasureTheory Metric
open PutnamBench

namespace Thsis.Unit90

/-- Unit 90: PutnamBench.putnam_1972_b1 (Putnam 1972 B1). Prove exactly this statement; do not change it. -/
theorem proof (S : ℝ → ℝ)
(hS : S = fun (x : ℝ) => ∑' n : ℕ, x^n * (x - 1)^(2*n) / (Nat.factorial n))
(p : ℕ → ℝ)
(hp : ∃ a : ℝ, a > 0 ∧ ∀ x ∈ ball 0 a, ∑' n : ℕ, (p n)*x^n = S x)
: ¬∃ n : ℕ, p n = 0 ∧ p (n + 1) = 0 ∧ p (n + 2) = 0 := by
  obtain ⟨a, ha, hp_eq⟩ := hp
  have hS_exp : ∀ x : ℝ, S x = Real.exp (x * (x - 1) ^ 2) := by
    intro x
    rw [hS, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    simp only [mul_pow, ← pow_mul]
  have hS_pos : ∀ x : ℝ, 0 < S x := fun x => by
    rw [hS_exp]
    exact Real.exp_pos _
  have hsumm : ∀ x ∈ ball (0 : ℝ) a, Summable (fun n => p n * x ^ n) := by
    intro x hx
    by_contra hns
    have hz : ∑' n : ℕ, p n * x ^ n = 0 := tsum_eq_zero_of_not_summable hns
    rw [hp_eq x hx] at hz
    exact (hS_pos x).ne' hz
  let P : FormalMultilinearSeries ℝ ℝ ℝ := FormalMultilinearSeries.ofScalars ℝ p
  have hP_norm : ∀ n, ‖P n‖ ≤ |p n| := by
    intro n
    dsimp only [P, FormalMultilinearSeries.ofScalars]
    rw [norm_smul, Real.norm_eq_abs]
    have hmk : ‖ContinuousMultilinearMap.mkPiAlgebraFin ℝ n ℝ‖ ≤ 1 := by
      apply ContinuousMultilinearMap.opNorm_le_bound zero_le_one
      intro m
      rw [ContinuousMultilinearMap.mkPiAlgebraFin_apply, one_mul, List.prod_ofFn, norm_prod]
    exact mul_le_of_le_one_right (abs_nonneg _) hmk
  let r₀ : NNReal := ⟨a / 4, by linarith⟩
  have hr₀_pos : (0 : NNReal) < r₀ := by
    change (0 : ℝ) < a / 4
    linarith
  have hP_rad : (r₀ : ENNReal) ≤ P.radius := by
    apply P.le_radius_of_summable
    have ha2 : a / 2 ∈ ball (0 : ℝ) a := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (by linarith)]
      linarith
    have htend : Filter.Tendsto (fun n => p n * (a / 2) ^ n) Filter.atTop (nhds 0) :=
      (hsumm (a / 2) ha2).tendsto_atTop_zero
    have hev : ∀ᶠ n in Filter.atTop, ‖P n‖ * (r₀ : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ n := by
      filter_upwards [htend.eventually (Metric.ball_mem_nhds 0 one_pos)] with n hn
      rw [dist_zero_right, Real.norm_eq_abs] at hn
      have h1 : ‖P n‖ * (r₀ : ℝ) ^ n ≤ |p n| * (a / 4) ^ n :=
        mul_le_mul_of_nonneg_right (hP_norm n) (by positivity)
      have h2 : |p n| * (a / 4) ^ n = |p n * (a / 2) ^ n| * (1 / 2 : ℝ) ^ n := by
        have ha4 : a / 4 = (a / 2) * (1 / 2) := by ring
        rw [ha4, mul_pow, ← mul_assoc, abs_mul, abs_pow, abs_of_pos (by linarith : (0 : ℝ) < a / 2)]
      have h3 : |p n * (a / 2) ^ n| * (1 / 2 : ℝ) ^ n ≤ 1 * (1 / 2 : ℝ) ^ n :=
        mul_le_mul_of_nonneg_right hn.le (by positivity)
      linarith
    refine Summable.of_norm_bounded_eventually_nat summable_geometric_two ?_
    filter_upwards [hev] with n hn
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (by positivity))]
    exact hn
  have hP : HasFPowerSeriesOnBall S P 0 (r₀ : ENNReal) :=
    { r_le := hP_rad
      r_pos := ENNReal.coe_pos.mpr hr₀_pos
      hasSum := by
        intro y hy
        rw [zero_add]
        have hy_ball : y ∈ ball (0 : ℝ) a := by
          rw [Metric.mem_eball, edist_zero_right] at hy
          rw [Metric.mem_ball, dist_zero_right]
          have h1 : (‖y‖₊ : ENNReal) < (r₀ : ENNReal) := hy
          have h2 : (‖y‖₊ : ℝ) < (r₀ : ℝ) := by exact_mod_cast h1
          change ‖y‖ < a / 4 at h2
          linarith
        have hsum_y := (hsumm y hy_ball).hasSum
        rw [hp_eq y hy_ball] at hsum_y
        have h_eq : (fun n => P n (fun _ => y)) = (fun n => p n * y ^ n) := by
          ext n
          dsimp only [P, FormalMultilinearSeries.ofScalars]
          simp [ContinuousMultilinearMap.mkPiAlgebraFin_apply, mul_comm]
        rw [h_eq]
        exact hsum_y }
  have hp_iter : ∀ n : ℕ, (n.factorial : ℝ) * p n = iteratedDeriv n S 0 := by
    intro n
    have hfs := hP.factorial_smul 1 n
    have hP1 : P n (fun _ => 1) = p n := by
      dsimp only [P, FormalMultilinearSeries.ofScalars]
      simp
    rw [hP1, nsmul_eq_mul] at hfs
    rw [hfs, iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod]
    simp
  have hp0 : p 0 = 1 := by
    have h0 := hp_iter 0
    simp only [Nat.factorial_zero, Nat.cast_one, one_mul, iteratedDeriv_zero] at h0
    rw [h0, hS_exp]
    simp
  let g : ℝ → ℝ := fun x => 3 * x ^ 2 - 4 * x + 1
  have hS_cd : ∀ n : ℕ, ContDiff ℝ n S := by
    intro n
    have : S = fun x => Real.exp (x * (x - 1) ^ 2) := funext hS_exp
    rw [this]
    fun_prop
  have hg_cd : ∀ n : ℕ, ContDiff ℝ n g := by
    intro n
    dsimp only [g]
    fun_prop
  have hS_deriv : deriv S = fun x => g x * S x := by
    ext x
    have hfun : S = fun y => Real.exp (y * (y - 1) ^ 2) := funext hS_exp
    rw [hfun]
    have hd : HasDerivAt (fun y : ℝ => Real.exp (y * (y - 1) ^ 2))
        (Real.exp (x * (x - 1) ^ 2) * (1 * (x - 1) ^ 2 + x * (2 * (x - 1) ^ 1 * 1))) x := by
      refine HasDerivAt.exp ?_
      refine HasDerivAt.mul (hasDerivAt_id x) ?_
      exact ((hasDerivAt_id x).sub_const 1).pow 2
    rw [hd.deriv]
    dsimp only [g]
    ring
  have hdg_at : ∀ x : ℝ, HasDerivAt g (6 * x - 4) x := by
    intro x
    have h1 : HasDerivAt g (3 * ((2 : ℕ) * x ^ (2 - 1)) - 4 * 1) x :=
      (((hasDerivAt_pow 2 x).const_mul 3).sub ((hasDerivAt_id x).const_mul 4)).add_const 1
    convert h1 using 1
    norm_num
    ring
  have hdg : deriv g = fun x => 6 * x - 4 := funext fun x => (hdg_at x).deriv
  have hg0 : iteratedDeriv 0 g 0 = 1 := by simp [g]
  have hg1 : iteratedDeriv 1 g 0 = -4 := by
    rw [iteratedDeriv_one, hdg]
    norm_num
  have hg2 : iteratedDeriv 2 g 0 = 6 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hdg]
    have hd2 : HasDerivAt (fun x : ℝ => 6 * x - 4) 6 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul 6).sub_const 4
    exact hd2.deriv
  have hg3 : ∀ k : ℕ, iteratedDeriv (k + 3) g = fun _ => 0 := by
    intro k
    induction k with
    | zero =>
      ext x
      rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, hdg]
      have hddg : deriv (fun y : ℝ => 6 * y - 4) = fun _ => 6 := by
        ext y
        have hd : HasDerivAt (fun z : ℝ => 6 * z - 4) 6 y := by
          simpa using ((hasDerivAt_id y).const_mul 6).sub_const 4
        exact hd.deriv
      rw [hddg, deriv_const']
    | succ k ih =>
      rw [show k + 1 + 3 = (k + 3) + 1 by omega, iteratedDeriv_succ, ih]
      ext x
      simp [deriv_const']
  have hrec : ∀ m : ℕ, (m + 3 : ℝ) * p (m + 3) = p (m + 2) - 4 * p (m + 1) + 3 * p m := by
    intro m
    have hmul : iteratedDeriv (m + 3) S 0 =
        ∑ k ∈ Finset.range (m + 3),
          ((m + 2).choose k : ℝ) * iteratedDeriv k g 0 * iteratedDeriv (m + 2 - k) S 0 := by
      rw [iteratedDeriv_succ', hS_deriv]
      exact iteratedDeriv_mul ((hg_cd (m + 2)).contDiffAt) ((hS_cd (m + 2)).contDiffAt)
    have hsplit : ∑ k ∈ Finset.range (m + 3),
          ((m + 2).choose k : ℝ) * iteratedDeriv k g 0 * iteratedDeriv (m + 2 - k) S 0 =
        ((m + 2).choose 0 : ℝ) * iteratedDeriv 0 g 0 * iteratedDeriv (m + 2) S 0 +
        ((m + 2).choose 1 : ℝ) * iteratedDeriv 1 g 0 * iteratedDeriv (m + 1) S 0 +
        ((m + 2).choose 2 : ℝ) * iteratedDeriv 2 g 0 * iteratedDeriv m S 0 := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ']
      have hrest : ∑ x ∈ Finset.range m,
          ((m + 2).choose (x + 3) : ℝ) * iteratedDeriv (x + 3) g 0 * iteratedDeriv (m + 2 - (x + 3)) S 0 = 0 := by
        apply Finset.sum_eq_zero
        intro x _
        rw [hg3 x]
        simp
      rw [hrest, zero_add]
      simp only [Nat.sub_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      ring
    rw [hsplit, hg0, hg1, hg2, ← hp_iter (m + 3), ← hp_iter (m + 2), ← hp_iter (m + 1), ← hp_iter m] at hmul
    have hc0 : ((m + 2).choose 0 : ℝ) = 1 := by simp
    have hc1 : ((m + 2).choose 1 : ℝ) = (m + 2 : ℝ) := by simp
    have hc2 : ((m + 2).choose 2 : ℝ) * 6 * (m.factorial : ℝ) = 3 * ((m + 2).factorial : ℝ) := by
      have hch := Nat.choose_mul_factorial_mul_factorial (show 2 ≤ m + 2 by omega)
      have hch' : ((m + 2).choose 2 : ℝ) * 2 * (m.factorial : ℝ) = ((m + 2).factorial : ℝ) := by
        have : (m + 2) - 2 = m := by omega
        rw [this] at hch
        exact_mod_cast hch
      linarith
    have hfact3 : ((m + 3).factorial : ℝ) = (m + 3 : ℝ) * ((m + 2).factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
      push_cast
      ring
    have hfact2 : ((m + 2).factorial : ℝ) = (m + 2 : ℝ) * ((m + 1).factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
      push_cast
      ring
    have hfact_pos : (0 : ℝ) < (m + 2).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
    rw [hc0, hc1, hfact3] at hmul
    have hmul' : ((m + 2).factorial : ℝ) * ((m + 3 : ℝ) * p (m + 3)) =
        ((m + 2).factorial : ℝ) * (p (m + 2) - 4 * p (m + 1) + 3 * p m) := by
      calc ((m + 2).factorial : ℝ) * ((m + 3 : ℝ) * p (m + 3))
          = (m + 3 : ℝ) * ((m + 2).factorial : ℝ) * p (m + 3) := by ring
        _ = 1 * 1 * (((m + 2).factorial : ℝ) * p (m + 2)) +
            (m + 2 : ℝ) * -4 * (((m + 1).factorial : ℝ) * p (m + 1)) +
            ((m + 2).choose 2 : ℝ) * 6 * ((m.factorial : ℝ) * p m) := hmul
        _ = ((m + 2).factorial : ℝ) * p (m + 2) -
            4 * ((m + 2 : ℝ) * ((m + 1).factorial : ℝ)) * p (m + 1) +
            (((m + 2).choose 2 : ℝ) * 6 * (m.factorial : ℝ)) * p m := by ring
        _ = ((m + 2).factorial : ℝ) * p (m + 2) -
            4 * ((m + 2).factorial : ℝ) * p (m + 1) +
            3 * ((m + 2).factorial : ℝ) * p m := by rw [← hfact2, hc2]
        _ = ((m + 2).factorial : ℝ) * (p (m + 2) - 4 * p (m + 1) + 3 * p m) := by ring
    exact mul_left_cancel₀ hfact_pos.ne' hmul'
  rintro ⟨n, hn⟩
  induction n with
  | zero =>
    linarith [hp0, hn.1]
  | succ m ih =>
    apply ih
    refine ⟨?_, hn.1, hn.2.1⟩
    have hm := hrec m
    rw [hn.1, hn.2.1, hn.2.2] at hm
    linarith

end Thsis.Unit90

