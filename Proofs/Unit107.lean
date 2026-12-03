import Statements.PutnamBench.Putnam1975B5

open Polynomial Real Complex Matrix Filter Topology Multiset
open PutnamBench

namespace Thsis.Unit107

private lemma hpow_le_exp : ∀ (m k : ℕ), (k : ℝ) ^ m ≤ (m.factorial : ℝ) * (Real.exp 1) ^ k := by
  intro m k
  have hexp_tsum : ∀ x : ℝ, Real.exp x = ∑' k : ℕ, x ^ k / (k.factorial : ℝ) := fun x => by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have hle : (k : ℝ) ^ m / (m.factorial : ℝ) ≤ Real.exp (k : ℝ) := by
    rw [hexp_tsum]
    exact Summable.le_tsum (Real.summable_pow_div_factorial (k : ℝ)) m (fun j _ => by positivity)
  have hexp_k : Real.exp (k : ℝ) = (Real.exp 1) ^ k := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (Real.exp_pos 1), Real.log_exp, one_mul]
  rw [hexp_k] at hle
  rw [mul_comm]
  exact (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos m))).mp hle

private lemma hsumm_term : ∀ (m : ℕ) (R : ℝ), 0 ≤ R →
    Summable (fun k : ℕ => (k : ℝ) ^ m * R ^ k / (k.factorial : ℝ)) := by
  intro m R hR
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
    ((Real.summable_pow_div_factorial (Real.exp 1 * R)).mul_left (m.factorial : ℝ))
  have h1 : (k : ℝ) ^ m * R ^ k ≤ (m.factorial : ℝ) * (Real.exp 1 * R) ^ k := by
    rw [mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hpow_le_exp m k) (pow_nonneg hR k)
  calc (k : ℝ) ^ m * R ^ k / (k.factorial : ℝ)
      ≤ (m.factorial : ℝ) * (Real.exp 1 * R) ^ k / (k.factorial : ℝ) :=
        div_le_div_of_nonneg_right h1 (by positivity)
    _ = (m.factorial : ℝ) * ((Real.exp 1 * R) ^ k / (k.factorial : ℝ)) := by ring

private noncomputable def g_sum (n : ℕ) (x : ℝ) : ℝ :=
  ∑' k : ℕ, (k : ℝ) ^ n * x ^ k / (k.factorial : ℝ)

private lemma hg_deriv (n : ℕ) (x : ℝ) :
    x * deriv (g_sum n) x = g_sum (n + 1) x := by
  let R : ℝ := |x| + 1
  have hR : 0 < R := by have := abs_nonneg x; linarith
  have hx_ball : x ∈ Metric.ball (0 : ℝ) R := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
    linarith
  let u : ℕ → ℝ := fun k => (k : ℝ) ^ (n + 1) * R ^ (k - 1) / (k.factorial : ℝ)
  have hu_summ : Summable u := by
    have hu_le : ∀ k : ℕ, u k ≤ R⁻¹ * ((k : ℝ) ^ (n + 1) * R ^ k / (k.factorial : ℝ)) := by
      intro k
      dsimp only [u]
      rcases k with _ | k
      · simp
      · simp only [Nat.add_one_sub_one]
        rw [show R ^ (k + 1) = R * R ^ k by ring]
        field_simp [hR.ne']
        rfl
    exact Summable.of_nonneg_of_le (fun k => by dsimp [u]; positivity) hu_le
      ((hsumm_term (n + 1) R hR.le).mul_left R⁻¹)
  let term : ℕ → ℝ → ℝ := fun k y => (k : ℝ) ^ n * y ^ k / (k.factorial : ℝ)
  let term' : ℕ → ℝ → ℝ := fun k y => (k : ℝ) ^ n * ((k : ℝ) * y ^ (k - 1)) / (k.factorial : ℝ)
  have hterm_d : ∀ k y, y ∈ Metric.ball (0 : ℝ) R → HasDerivAt (term k) (term' k y) y := by
    intro k y _
    dsimp only [term, term']
    exact (((hasDerivAt_pow k y).const_mul ((k : ℝ) ^ n)).div_const (k.factorial : ℝ))
  have hterm_bd : ∀ k y, y ∈ Metric.ball (0 : ℝ) R → ‖term' k y‖ ≤ u k := by
    intro k y hy
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hy
    dsimp only [term', u]
    rw [Real.norm_eq_abs, abs_div,
      abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos k) : (0 : ℝ) < k.factorial)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity), abs_pow]
    have hpow_le : |y| ^ (k - 1) ≤ R ^ (k - 1) := pow_le_pow_left₀ (abs_nonneg y) hy.le (k - 1)
    calc (k : ℝ) ^ n * ((k : ℝ) * |y| ^ (k - 1))
        = (k : ℝ) ^ (n + 1) * |y| ^ (k - 1) := by rw [pow_succ, mul_assoc]
      _ ≤ (k : ℝ) ^ (n + 1) * R ^ (k - 1) := mul_le_mul_of_nonneg_left hpow_le (by positivity)
  have hterm0 : Summable (fun k => term k 0) := by
    refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) (hsumm_term n R hR.le)
    · dsimp [term]; rcases k with _ | k <;> simp
    · dsimp [term]
      rcases k with _ | k
      · simp
      · simp [zero_pow (Nat.succ_ne_zero k)]
        positivity
  have hd_g : HasDerivAt (g_sum n) (∑' k : ℕ, term' k x) x :=
    hasDerivAt_tsum_of_isPreconnected hu_summ Metric.isOpen_ball (convex_ball 0 R).isPreconnected
      hterm_d hterm_bd (Metric.mem_ball_self hR) hterm0 hx_ball
  rw [hd_g.deriv]
  dsimp only [g_sum]
  rw [← tsum_mul_left]
  congr 1
  ext k
  dsimp only [term']
  rcases k with _ | k
  · simp
  · simp only [Nat.add_one_sub_one, pow_succ]
    ring

private lemma htsum_double :
    ∑' n : ℕ, (∑' k : ℕ, (k : ℝ) ^ n / ((k.factorial : ℝ) * (n.factorial : ℝ))) =
      Real.exp (Real.exp 1) := by
  have hexp_eq : ∀ x : ℝ, (Real.exp 1) ^ x = Real.exp x := fun x => by
    rw [Real.rpow_def_of_pos (Real.exp_pos 1), Real.log_exp, one_mul]
  have hexp_tsum : ∀ x : ℝ, Real.exp x = ∑' k : ℕ, x ^ k / (k.factorial : ℝ) := fun x => by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have ha_nonneg : (0 : ℕ × ℕ → ℝ) ≤ fun p => (p.1 : ℝ) ^ p.2 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ)) :=
    fun p => div_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have ha_summ_k : ∀ k : ℕ, Summable (fun n : ℕ => (k : ℝ) ^ n / ((k.factorial : ℝ) * (n.factorial : ℝ))) := fun k => by
    have heq : (fun n : ℕ => (k : ℝ) ^ n / ((k.factorial : ℝ) * (n.factorial : ℝ))) =
        (fun n : ℕ => (k.factorial : ℝ)⁻¹ * ((k : ℝ) ^ n / (n.factorial : ℝ))) := by
      ext n; ring
    rw [heq]
    exact (Real.summable_pow_div_factorial (k : ℝ)).mul_left _
  have ha_tsum_k : ∀ k : ℕ, ∑' n : ℕ, (k : ℝ) ^ n / ((k.factorial : ℝ) * (n.factorial : ℝ)) =
      (Real.exp 1) ^ k / (k.factorial : ℝ) := fun k => by
    have heq : (fun n : ℕ => (k : ℝ) ^ n / ((k.factorial : ℝ) * (n.factorial : ℝ))) =
        (fun n : ℕ => (k.factorial : ℝ)⁻¹ * ((k : ℝ) ^ n / (n.factorial : ℝ))) := by
      ext n; ring
    rw [heq, tsum_mul_left, ← hexp_tsum (k : ℝ), ← hexp_eq (k : ℝ), Real.rpow_natCast]
    ring
  have ha_summ_outer : Summable (fun k : ℕ => ∑' n : ℕ, (k : ℝ) ^ n / ((k.factorial : ℝ) * (n.factorial : ℝ))) := by
    rw [show (fun k : ℕ => ∑' n : ℕ, (k : ℝ) ^ n / ((k.factorial : ℝ) * (n.factorial : ℝ))) =
        (fun k : ℕ => (Real.exp 1) ^ k / (k.factorial : ℝ)) from funext ha_tsum_k]
    exact Real.summable_pow_div_factorial (Real.exp 1)
  have ha_summ : Summable (Function.uncurry (fun k n : ℕ => (k : ℝ) ^ n / ((k.factorial : ℝ) * (n.factorial : ℝ)))) :=
    (summable_prod_of_nonneg ha_nonneg).mpr ⟨ha_summ_k, ha_summ_outer⟩
  rw [ha_summ.tsum_comm, show (fun k : ℕ => ∑' n : ℕ, (k : ℝ) ^ n / ((k.factorial : ℝ) * (n.factorial : ℝ))) =
      (fun k : ℕ => (Real.exp 1) ^ k / (k.factorial : ℝ)) from funext ha_tsum_k]
  exact (hexp_tsum (Real.exp 1)).symm

/-- Unit 107: PutnamBench.putnam_1975_b5 (Putnam 1975 B5). Prove exactly this statement; do not change it. -/
theorem proof (e : ℝ)
(he : e = Real.exp 1)
(f : ℕ → ℝ → ℝ)
(h0 : ∀ x : ℝ, f 0 x = e^x)
(hf : ∀ n : ℕ, ∀ x : ℝ, f (n + 1) x = x * (deriv (f n) x))
: ∑' n : ℕ, (f n 1)/(Nat.factorial n) = e^e := by
  have hexp_eq : ∀ x : ℝ, e ^ x = Real.exp x := fun x => by
    rw [he, Real.rpow_def_of_pos (Real.exp_pos 1), Real.log_exp, one_mul]
  have hexp_tsum : ∀ x : ℝ, Real.exp x = ∑' k : ℕ, x ^ k / (k.factorial : ℝ) := fun x => by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have hf_eq : ∀ n : ℕ, f n = g_sum n := by
    intro n
    induction n with
    | zero =>
      ext x
      rw [h0 x, hexp_eq x, hexp_tsum x]
      simp [g_sum]
    | succ n ih =>
      ext x
      rw [hf n x, ih]
      exact hg_deriv n x
  have hf1_eq : ∀ n : ℕ, f n 1 / (Nat.factorial n : ℝ) =
      ∑' k : ℕ, (k : ℝ) ^ n / ((k.factorial : ℝ) * (n.factorial : ℝ)) := by
    intro n
    rw [hf_eq n, g_sum, div_eq_mul_inv, ← tsum_mul_right]
    congr 1
    ext k
    simp only [one_pow, mul_one]
    ring
  simp_rw [hf1_eq]
  rw [htsum_double, ← he, ← hexp_eq e]

end Thsis.Unit107

