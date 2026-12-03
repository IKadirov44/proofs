import Statements.PutnamBench.Putnam1970A1

open Metric Set EuclideanGeometry Filter Topology
open PutnamBench

namespace Thsis.Unit71

private lemma hasSum_exp_mul_cos (a b x : ℝ) (ha : a > 0) :
    let r : ℝ := Real.sqrt (a ^ 2 + b ^ 2)
    let θ : ℝ := Real.arctan (b / a)
    HasSum (fun n : ℕ => (r ^ n * Real.cos (n * θ) / (n.factorial : ℝ)) * x ^ n)
      (Real.exp (a * x) * Real.cos (b * x)) := by
  intro r θ
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hsqrt : Real.sqrt (1 + (b / a) ^ 2) = r / a := by
    have h1 : r / a = Real.sqrt ((a ^ 2 + b ^ 2) / a ^ 2) := by
      dsimp [r]
      rw [Real.sqrt_div (by positivity), Real.sqrt_sq (le_of_lt ha)]
    rw [h1]
    congr 1
    field_simp [ne_of_gt ha]
  have hcos : Real.cos θ = a / r := by
    dsimp [θ]
    rw [Real.cos_arctan, hsqrt]
    field_simp [ne_of_gt ha, ne_of_gt hr_pos]
  have hsin : Real.sin θ = b / r := by
    dsimp [θ]
    rw [Real.sin_arctan, hsqrt]
    field_simp [ne_of_gt ha, ne_of_gt hr_pos]
  let z : ℂ := (a : ℂ) + (b : ℂ) * Complex.I
  have hz_polar : z = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
    apply Complex.ext
    · simp only [z, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, sub_zero, mul_one, zero_mul, add_zero]
      field_simp [ne_of_gt hr_pos]
    · simp only [z, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_mul, add_zero, zero_add]
      field_simp [ne_of_gt hr_pos]
  have hexp_re : (Complex.exp (z * (x : ℂ))).re = Real.exp (a * x) * Real.cos (b * x) := by
    have hzx : z * (x : ℂ) = ((a * x : ℝ) : ℂ) + ((b * x : ℝ) : ℂ) * Complex.I := by
      dsimp [z]; push_cast; ring
    rw [hzx, Complex.exp_add, Complex.exp_mul_I, ← Complex.ofReal_exp, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin]
    simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, sub_zero, mul_one, zero_mul, add_zero, zero_add]
  have hterm_re : ∀ n : ℕ,
      (((z * (x : ℂ)) ^ n) / (n.factorial : ℂ)).re =
      (r ^ n * Real.cos (n * θ) / (n.factorial : ℝ)) * x ^ n := by
    intro n
    rw [mul_pow, hz_polar, mul_pow, ← Complex.exp_nat_mul]
    have hmul_arg : (n : ℂ) * ((θ : ℂ) * Complex.I) = ((n * θ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hmul_arg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hfac : ((n.factorial : ℝ) : ℂ) = (n.factorial : ℂ) := by norm_cast
    rw [← hfac, ← Complex.ofReal_pow, ← Complex.ofReal_pow]
    have hre : ∀ u v : ℝ, (((u : ℂ) + (v : ℂ) * Complex.I) / ((n.factorial : ℝ) : ℂ)).re = u / (n.factorial : ℝ) := by
      intro u v
      rw [div_eq_mul_inv, ← Complex.ofReal_inv]
      simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_zero, sub_zero, mul_one, zero_mul, add_zero, zero_add, div_eq_mul_inv]
    have hcomb :
        ((r ^ n : ℝ) : ℂ) * (((Real.cos (↑n * θ) : ℝ) : ℂ) + ((Real.sin (↑n * θ) : ℝ) : ℂ) * Complex.I) * ((x ^ n : ℝ) : ℂ) =
        (((r ^ n * Real.cos (↑n * θ) * x ^ n : ℝ) : ℂ) + ((r ^ n * Real.sin (↑n * θ) * x ^ n : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [hcomb, hre]
    ring
  have hC_sum : HasSum (fun n : ℕ => (z * (x : ℂ)) ^ n / (n.factorial : ℂ)) (Complex.exp (z * (x : ℂ))) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp (z * (x : ℂ))
  have hR_sum := (Complex.reCLM.hasSum hC_sum)
  simpa only [Complex.reCLM_apply, hexp_re, hterm_re] using hR_sum

private lemma tsum_pow_unique {p q : ℕ → ℝ} {x₀ : ℝ} (hx₀ : 0 < x₀)
    (hp_sum : Summable (fun n => p n * x₀ ^ n))
    (hq_sum : Summable (fun n => q n * x₀ ^ n))
    (heq : ∀ x : ℝ, 0 < x → x < x₀ → (∑' n : ℕ, p n * x ^ n) = (∑' n : ℕ, q n * x ^ n)) :
    ∀ n : ℕ, p n = q n := by
  have hbound : ∀ (u : ℕ → ℝ), Summable (fun n => u n * x₀ ^ n) →
      ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, |u n| * x₀ ^ n ≤ M := by
    intro u hu
    have htend : Tendsto (fun n => |u n * x₀ ^ n|) atTop (𝓝 0) := by
      simpa [Real.norm_eq_abs] using hu.tendsto_atTop_zero.norm
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) 1 (by norm_num)
    by_cases hN0 : N = 0
    · refine ⟨1, by norm_num, fun n => ?_⟩
      have h1 := hN n (by omega)
      rw [Real.dist_eq, sub_zero, abs_abs] at h1
      rw [abs_mul, abs_pow, abs_of_pos hx₀] at h1
      linarith
    · let M' : ℝ := max 1 ((Finset.range N).sup' (Finset.nonempty_range_iff.mpr hN0) (fun n => |u n * x₀ ^ n|))
      refine ⟨M', le_trans (by norm_num) (le_max_left _ _), fun n => ?_⟩
      by_cases hn : n < N
      · have h1 : |u n * x₀ ^ n| ≤ (Finset.range N).sup' (Finset.nonempty_range_iff.mpr hN0) (fun m => |u m * x₀ ^ m|) :=
          Finset.le_sup' (fun m => |u m * x₀ ^ m|) (Finset.mem_range.mpr hn)
        have h2 := le_trans h1 (le_max_right 1 _)
        rwa [abs_mul, abs_pow, abs_of_pos hx₀] at h2
      · have h1 := hN n (by omega)
        rw [Real.dist_eq, sub_zero, abs_abs, abs_mul, abs_pow, abs_of_pos hx₀] at h1
        exact le_trans (le_of_lt h1) (le_max_left _ _)
  obtain ⟨Mp, hMp0, hMp⟩ := hbound p hp_sum
  obtain ⟨Mq, hMq0, hMq⟩ := hbound q hq_sum
  have hsum_small : ∀ (u : ℕ → ℝ) (M : ℝ), 0 ≤ M → (∀ n, |u n| * x₀ ^ n ≤ M) →
      ∀ x : ℝ, 0 < x → x ≤ x₀ / 2 → Summable (fun n => u n * x ^ n) := by
    intro u M hM0 hM x hx0 hxle
    refine Summable.of_norm_bounded (g := fun n => M * (1 / 2 : ℝ) ^ n) ?_ ?_
    · exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left M
    · intro n
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hx0]
      have h1 : x ^ n ≤ (x₀ / 2) ^ n := pow_le_pow_left₀ (le_of_lt hx0) hxle n
      have h2 : |u n| * x ^ n ≤ |u n| * (x₀ / 2) ^ n :=
        mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      have h3 : |u n| * (x₀ / 2) ^ n = (|u n| * x₀ ^ n) * (1 / 2 : ℝ) ^ n := by
        rw [div_pow, one_div, inv_pow]; ring
      rw [h3] at h2
      exact le_trans h2 (mul_le_mul_of_nonneg_right (hM n) (by positivity))
  have htail_bound : ∀ (u : ℕ → ℝ) (M : ℝ), 0 ≤ M → (∀ n, |u n| * x₀ ^ n ≤ M) →
      ∀ (n : ℕ) (x : ℝ), 0 < x → x ≤ x₀ / 2 →
      |∑' m : ℕ, u (m + (n + 1)) * x ^ m| ≤ 2 * M / x₀ ^ (n + 1) := by
    intro u M hM0 hM n x hx0 hxle
    have hsum_tail : Summable (fun m : ℕ => M / x₀ ^ (n + 1) * (1 / 2 : ℝ) ^ m) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hle_m : ∀ m : ℕ, ‖u (m + (n + 1)) * x ^ m‖ ≤ M / x₀ ^ (n + 1) * (1 / 2 : ℝ) ^ m := by
      intro m
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hx0]
      have h1 : x ^ m ≤ (x₀ / 2) ^ m := pow_le_pow_left₀ (le_of_lt hx0) hxle m
      have h2 : |u (m + (n + 1))| * x ^ m ≤ |u (m + (n + 1))| * (x₀ / 2) ^ m :=
        mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      have h3 : |u (m + (n + 1))| * x₀ ^ (m + (n + 1)) ≤ M := hM (m + (n + 1))
      have hx0_pos : 0 < x₀ ^ (n + 1) := pow_pos hx₀ (n + 1)
      have h4 : |u (m + (n + 1))| * (x₀ / 2) ^ m =
          (|u (m + (n + 1))| * x₀ ^ (m + (n + 1))) / x₀ ^ (n + 1) * (1 / 2 : ℝ) ^ m := by
        rw [pow_add, div_pow, one_div, inv_pow]
        field_simp [ne_of_gt hx0_pos]
      rw [h4] at h2
      have h5 : (|u (m + (n + 1))| * x₀ ^ (m + (n + 1))) / x₀ ^ (n + 1) ≤ M / x₀ ^ (n + 1) :=
        div_le_div_of_nonneg_right h3 (le_of_lt hx0_pos)
      exact le_trans h2 (mul_le_mul_of_nonneg_right h5 (by positivity))
    have hsum_norm : Summable (fun m : ℕ => ‖u (m + (n + 1)) * x ^ m‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle_m hsum_tail
    have hnorm := norm_tsum_le_tsum_norm hsum_norm
    have htsum_le := Summable.tsum_le_tsum hle_m hsum_norm hsum_tail
    have hgeom : (∑' m : ℕ, M / x₀ ^ (n + 1) * (1 / 2 : ℝ) ^ m) = 2 * M / x₀ ^ (n + 1) := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      ring
    rw [Real.norm_eq_abs] at hnorm
    linarith
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_contra hne
    have hdiff_pos : 0 < |p n - q n| := abs_pos.mpr (sub_ne_zero.mpr hne)
    let C : ℝ := 2 * Mp / x₀ ^ (n + 1) + 2 * Mq / x₀ ^ (n + 1) + 1
    have hC_pos : 0 < C := by
      dsimp [C]
      have : 0 ≤ 2 * Mp / x₀ ^ (n + 1) := by positivity
      have : 0 ≤ 2 * Mq / x₀ ^ (n + 1) := by positivity
      linarith
    let x : ℝ := min (x₀ / 2) (|p n - q n| / (2 * C))
    have hx0 : 0 < x := lt_min (by positivity) (by positivity)
    have hxle : x ≤ x₀ / 2 := min_le_left _ _
    have hx_lt : x < x₀ := lt_of_le_of_lt hxle (by linarith)
    have hsp : Summable (fun m => p m * x ^ m) := hsum_small p Mp hMp0 hMp x hx0 hxle
    have hsq : Summable (fun m => q m * x ^ m) := hsum_small q Mq hMq0 hMq x hx0 hxle
    have hsplit_p := hsp.sum_add_tsum_nat_add (n + 1)
    have hsplit_q := hsq.sum_add_tsum_nat_add (n + 1)
    have heqx := heq x hx0 hx_lt
    rw [← hsplit_p, ← hsplit_q, Finset.sum_range_succ, Finset.sum_range_succ] at heqx
    have hprev : ∑ i ∈ Finset.range n, p i * x ^ i = ∑ i ∈ Finset.range n, q i * x ^ i := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [ih i (Finset.mem_range.mp hi)]
    rw [hprev] at heqx
    have htail_p : ∑' m : ℕ, p (m + (n + 1)) * x ^ (m + (n + 1)) =
        x ^ (n + 1) * ∑' m : ℕ, p (m + (n + 1)) * x ^ m := by
      rw [← tsum_mul_left]
      congr 1; ext m; rw [pow_add]; ring
    have htail_q : ∑' m : ℕ, q (m + (n + 1)) * x ^ (m + (n + 1)) =
        x ^ (n + 1) * ∑' m : ℕ, q (m + (n + 1)) * x ^ m := by
      rw [← tsum_mul_left]
      congr 1; ext m; rw [pow_add]; ring
    rw [htail_p, htail_q] at heqx
    have hsub : (p n - q n) * x ^ n =
        x ^ n * (x * ((∑' m : ℕ, q (m + (n + 1)) * x ^ m) - (∑' m : ℕ, p (m + (n + 1)) * x ^ m))) := by
      rw [pow_succ] at heqx
      linarith
    have hxn_pos : 0 < x ^ n := pow_pos hx0 n
    have hcancel : p n - q n =
        x * ((∑' m : ℕ, q (m + (n + 1)) * x ^ m) - (∑' m : ℕ, p (m + (n + 1)) * x ^ m)) := by
      have h := mul_right_cancel₀ (ne_of_gt hxn_pos) (by linarith : (p n - q n) * x ^ n =
        (x * ((∑' m : ℕ, q (m + (n + 1)) * x ^ m) - (∑' m : ℕ, p (m + (n + 1)) * x ^ m))) * x ^ n)
      exact h
    have htp := htail_bound p Mp hMp0 hMp n x hx0 hxle
    have htq := htail_bound q Mq hMq0 hMq n x hx0 hxle
    have habs_le : |p n - q n| ≤ x * C := by
      rw [hcancel, abs_mul, abs_of_pos hx0]
      have htri : |(∑' m : ℕ, q (m + (n + 1)) * x ^ m) - (∑' m : ℕ, p (m + (n + 1)) * x ^ m)| ≤ C := by
        have h1 := abs_sub (∑' m : ℕ, q (m + (n + 1)) * x ^ m) (∑' m : ℕ, p (m + (n + 1)) * x ^ m)
        dsimp [C]
        linarith
      exact mul_le_mul_of_nonneg_left htri (le_of_lt hx0)
    have hxC : x * C ≤ |p n - q n| / 2 := by
      have h1 : x ≤ |p n - q n| / (2 * C) := min_le_right _ _
      have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hC_pos)
      have h3 : |p n - q n| / (2 * C) * C = |p n - q n| / 2 := by
        field_simp [ne_of_gt hC_pos]
      linarith
    linarith

/-- Unit 71: PutnamBench.putnam_1970_a1 (Putnam 1970 A1). Prove exactly this statement; do not change it. -/
theorem proof (a b : ℝ)
(ha : a > 0)
(hb : b > 0)
(f : ℝ → ℝ)
(f_def : f = fun x : ℝ => Real.exp (a*x) * Real.cos (b*x))
(p : ℕ → ℝ)
(hp : ∃ c : ℝ, c > 0 ∧ ∀ x ∈ ball 0 c, ∑' n : ℕ, (p n)*x^n = f x)
(S : Set ℕ)
(S_def : S = {n : ℕ | p n = 0})
: S = ∅ ∨ ¬Finite S := by
  obtain ⟨c, hc_pos, hpc⟩ := hp
  let r : ℝ := Real.sqrt (a ^ 2 + b ^ 2)
  let θ : ℝ := Real.arctan (b / a)
  let q : ℕ → ℝ := fun n => r ^ n * Real.cos (n * θ) / (n.factorial : ℝ)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  let x₀ : ℝ := min (c / 2) (Real.pi / (4 * b))
  have hx₀_pos : 0 < x₀ := lt_min (by positivity) (by positivity)
  have hx₀_mem : x₀ ∈ ball (0 : ℝ) c := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx₀_pos]
    have h1 : x₀ ≤ c / 2 := min_le_left _ _
    linarith
  have hfx₀_pos : 0 < f x₀ := by
    rw [f_def]
    have hbx_pos : 0 < b * x₀ := mul_pos hb hx₀_pos
    have hbx_lt : b * x₀ < Real.pi / 2 := by
      have h1 : x₀ ≤ Real.pi / (4 * b) := min_le_right _ _
      have h2 : b * x₀ ≤ b * (Real.pi / (4 * b)) := mul_le_mul_of_nonneg_left h1 (le_of_lt hb)
      have h3 : b * (Real.pi / (4 * b)) = Real.pi / 4 := by field_simp [ne_of_gt hb]
      linarith [Real.pi_pos]
    have hcos_pos : 0 < Real.cos (b * x₀) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hbx_lt⟩
    exact mul_pos (Real.exp_pos _) hcos_pos
  have hp_sum : Summable (fun n : ℕ => p n * x₀ ^ n) := by
    by_contra hns
    have h0 : ∑' n : ℕ, p n * x₀ ^ n = 0 := tsum_eq_zero_of_not_summable hns
    have h1 := hpc x₀ hx₀_mem
    linarith
  have hq_sum : Summable (fun n : ℕ => q n * x₀ ^ n) :=
    (hasSum_exp_mul_cos a b x₀ ha).summable
  have hpq : ∀ n : ℕ, p n = q n := by
    refine tsum_pow_unique hx₀_pos hp_sum hq_sum fun x hx0 hxlt => ?_
    have hx_mem : x ∈ ball (0 : ℝ) c := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx0]
      have h1 : x₀ ≤ c / 2 := min_le_left _ _
      linarith
    rw [hpc x hx_mem, f_def, (hasSum_exp_mul_cos a b x ha).tsum_eq]
  by_cases hS : S = ∅
  · exact Or.inl hS
  · right
    have hSne : S.Nonempty := Set.nonempty_iff_ne_empty.mpr hS
    obtain ⟨n₀, hn₀⟩ := hSne
    rw [S_def] at hn₀
    have hpn₀ : p n₀ = 0 := hn₀
    rw [hpq n₀] at hpn₀
    have hcos0 : Real.cos (n₀ * θ) = 0 := by
      dsimp [q] at hpn₀
      have hfac : (n₀.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n₀)
      have hrn : r ^ n₀ ≠ 0 := pow_ne_zero n₀ (ne_of_gt hr_pos)
      have h1 : r ^ n₀ * Real.cos (n₀ * θ) = 0 := (div_eq_zero_iff.mp hpn₀).resolve_right hfac
      exact (mul_eq_zero.mp h1).resolve_left hrn
    have hn₀_pos : 0 < n₀ := by
      by_contra h0
      have hn0 : n₀ = 0 := by omega
      rw [hn0] at hcos0
      simp at hcos0
    obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.mp hcos0
    have hinf : S.Infinite := by
      refine Set.infinite_of_injective_forall_mem (f := fun m : ℕ => (2 * m + 1) * n₀) ?_ ?_
      · intro m₁ m₂ h
        have h1 : 2 * m₁ + 1 = 2 * m₂ + 1 := Nat.eq_of_mul_eq_mul_right hn₀_pos h
        omega
      · intro m
        rw [S_def]
        change p ((2 * m + 1) * n₀) = 0
        rw [hpq]
        dsimp [q]
        have hcos_m : Real.cos ((((2 * m + 1) * n₀ : ℕ) : ℝ) * θ) = 0 := by
          rw [Real.cos_eq_zero_iff]
          refine ⟨(2 * (m : ℤ) + 1) * k + (m : ℤ), ?_⟩
          push_cast
          have h1 : ((2 * (m : ℝ) + 1) * (n₀ : ℝ)) * θ = (2 * (m : ℝ) + 1) * ((n₀ : ℝ) * θ) := by ring
          rw [h1, hk]
          ring
        rw [hcos_m, mul_zero, zero_div]
    exact hinf.not_finite

end Thsis.Unit71
