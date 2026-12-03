import Statements.PutnamBench.Putnam1974B5

open Set Nat Polynomial Filter Topology
open PutnamBench

namespace Thsis.Unit104

/-- Unit 104: PutnamBench.putnam_1974_b5 (Putnam 1974 B5). Prove exactly this statement; do not change it. -/
theorem proof : ∀ n ≥ 0, ∑ i ∈ Finset.Icc (0 : ℕ) n, (n^i : ℝ)/(Nat.factorial i) > (Real.exp n)/2 := by
  intro n _
  by_cases hn0 : n = 0
  · subst hn0
    simp only [Finset.Icc_self, Finset.sum_singleton, pow_zero, Nat.factorial_zero, Nat.cast_one,
      div_one, Nat.cast_zero, Real.exp_zero]
    norm_num
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
  let F : ℝ → ℝ := fun x => ∑ i ∈ Finset.range (n + 1), x ^ i / (Nat.factorial i : ℝ)
  have hF_eq : ∀ x : ℝ, ∑ i ∈ Finset.Icc (0 : ℕ) n, x ^ i / (Nat.factorial i : ℝ) = F x := by
    intro x
    congr 1
    ext i
    simp [Finset.mem_Icc, Finset.mem_range, Nat.lt_succ_iff]
  rw [hF_eq]
  have hF_deriv : ∀ x : ℝ, HasDerivAt F (F x - x ^ n / (Nat.factorial n : ℝ)) x := by
    intro x
    have h_sum : HasDerivAt F (∑ i ∈ Finset.range (n + 1),
        (i : ℝ) * x ^ (i - 1) / (Nat.factorial i : ℝ)) x := by
      apply HasDerivAt.fun_sum
      intro i _
      rcases i with _ | i
      · simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, Nat.cast_zero, zero_mul,
          zero_div]
        exact hasDerivAt_const x 1
      · have h_pow : HasDerivAt (fun t : ℝ => t ^ (i + 1)) ((↑(i + 1) : ℝ) * x ^ i) x :=
          hasDerivAt_pow (i + 1) x
        simpa [Nat.cast_add, Nat.cast_one] using h_pow.div_const (Nat.factorial (i + 1) : ℝ)
    convert h_sum using 1
    have h_shift : ∑ i ∈ Finset.range (n + 1), (i : ℝ) * x ^ (i - 1) / (Nat.factorial i : ℝ) =
        ∑ i ∈ Finset.range n, x ^ i / (Nat.factorial i : ℝ) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, zero_div, add_zero]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have hi1 : (i : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hi1]
    rw [h_shift]
    dsimp [F]
    rw [Finset.sum_range_succ]
    ring
  let G : ℝ → ℝ := fun x => Real.exp (-x) * F x
  have hG_deriv : ∀ x : ℝ, HasDerivAt G (- (x ^ n * Real.exp (-x) / (Nat.factorial n : ℝ))) x := by
    intro x
    have h_exp : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-x)) x := by
      simpa using (hasDerivAt_neg x).exp
    exact (h_exp.mul (hF_deriv x)).congr_deriv (by ring)
  have h_neg_G_deriv : ∀ x : ℝ, HasDerivAt (fun t => -G t) (x ^ n * Real.exp (-x) / (Nat.factorial n : ℝ)) x :=
    fun x => (hG_deriv x).neg.congr_deriv (neg_neg _)
  have h_cont_integrand : Continuous (fun t : ℝ => t ^ n * Real.exp (-t) / (Nat.factorial n : ℝ)) := by
    fun_prop
  have h_int1 : ∫ t in (0 : ℝ)..n, t ^ n * Real.exp (-t) / (Nat.factorial n : ℝ) =
      1 - Real.exp (-n) * F n := by
    have h_ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => h_neg_G_deriv t) (h_cont_integrand.intervalIntegrable 0 n)
    have hF0 : F 0 = 1 := by
      dsimp [F]
      rw [Finset.sum_range_succ']
      simp
    rw [h_ftc]
    dsimp [G]
    rw [neg_zero, Real.exp_zero, one_mul, hF0]
    ring
  have h_int2 : ∫ t in (n : ℝ)..(2 * n), t ^ n * Real.exp (-t) / (Nat.factorial n : ℝ) =
      Real.exp (-n) * F n - Real.exp (-(2 * n)) * F (2 * n) := by
    have h_ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => h_neg_G_deriv t) (h_cont_integrand.intervalIntegrable n (2 * n))
    rw [h_ftc]
    dsimp [G]
    ring
  have hF_2n_pos : 0 < F (2 * n) := by
    dsimp [F]
    rw [Finset.sum_range_succ']
    have h_sum_nn : 0 ≤ ∑ i ∈ Finset.range n, (2 * (n : ℝ)) ^ (i + 1) / (Nat.factorial (i + 1) : ℝ) :=
      Finset.sum_nonneg fun i _ => by positivity
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    linarith
  have h_int_lt : ∫ t in (0 : ℝ)..n, t ^ n * Real.exp (-t) / (Nat.factorial n : ℝ) <
      ∫ t in (n : ℝ)..(2 * n), t ^ n * Real.exp (-t) / (Nat.factorial n : ℝ) := by
    rw [intervalIntegral.integral_div, intervalIntegral.integral_div]
    apply div_lt_div_of_pos_right _ (Nat.cast_pos.mpr (Nat.factorial_pos n))
    have h_lhs_sub : ∫ t in (0 : ℝ)..n, t ^ n * Real.exp (-t) =
        ∫ s in (0 : ℝ)..n, (n - s) ^ n * Real.exp (-(n - s)) := by
      have := intervalIntegral.integral_comp_sub_left (fun t : ℝ => t ^ n * Real.exp (-t)) (n : ℝ)
        (a := (0 : ℝ)) (b := n)
      simpa using this.symm
    have h_rhs_add : ∫ t in (n : ℝ)..(2 * n), t ^ n * Real.exp (-t) =
        ∫ s in (0 : ℝ)..n, (n + s) ^ n * Real.exp (-(n + s)) := by
      have := intervalIntegral.integral_comp_add_left (fun t : ℝ => t ^ n * Real.exp (-t)) (n : ℝ)
        (a := (0 : ℝ)) (b := n)
      simpa [two_mul] using this.symm
    rw [h_lhs_sub, h_rhs_add]
    have h_strict : ∀ x ∈ Ioo (0 : ℝ) 1, (1 - x) * Real.exp x < (1 + x) * Real.exp (-x) := by
      intro x hx
      let g : ℝ → ℝ := fun u => (1 + u) * Real.exp (-u) - (1 - u) * Real.exp u
      have hg_deriv : ∀ u : ℝ, HasDerivAt g (u * (Real.exp u - Real.exp (-u))) u := by
        intro u
        have h1 : HasDerivAt (fun t => (1 + t) * Real.exp (-t))
            (1 * Real.exp (-u) + (1 + u) * (Real.exp (-u) * -1)) u :=
          ((hasDerivAt_id u).const_add 1).mul (hasDerivAt_neg u).exp
        have h2 : HasDerivAt (fun t => (1 - t) * Real.exp t)
            ((-1) * Real.exp u + (1 - u) * Real.exp u) u :=
          ((hasDerivAt_id u).const_sub 1).mul (Real.hasDerivAt_exp u)
        exact (h1.sub h2).congr_deriv (by ring)
      have hg0 : g 0 = 0 := by simp [g]
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g
        (fun u => u * (Real.exp u - Real.exp (-u))) hx.1
        (fun u _ => (hg_deriv u).continuousAt.continuousWithinAt)
        (fun u _ => hg_deriv u)
      have hc_pos : 0 < c := hc.1
      have h_exp_lt : Real.exp (-c) < Real.exp c := Real.exp_lt_exp.mpr (by linarith)
      have h_slope_pos : 0 < c * (Real.exp c - Real.exp (-c)) :=
        mul_pos hc_pos (sub_pos.mpr h_exp_lt)
      have hg_pos : 0 < g x := by
        rw [hg0, sub_zero, sub_zero] at hslope
        have hgx : g x = c * (Real.exp c - Real.exp (-c)) * x := ((eq_div_iff hx.1.ne').mp hslope).symm
        rw [hgx]
        exact mul_pos h_slope_pos hx.1
      dsimp [g] at hg_pos
      linarith
    have h_pt_lt : ∀ s ∈ Ioo (0 : ℝ) n,
        (n - s) ^ n * Real.exp (-(n - s)) < (n + s) ^ n * Real.exp (-(n + s)) := by
      intro s hs
      have hx_mem : s / n ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hs.1 hn_pos, (div_lt_one hn_pos).mpr hs.2⟩
      have h_ineq := h_strict (s / n) hx_mem
      have h_mul : (n - s) * Real.exp (s / n) < (n + s) * Real.exp (-s / n) := by
        have := mul_lt_mul_of_pos_left h_ineq hn_pos
        have h_lhs_eq : (n : ℝ) * ((1 - s / n) * Real.exp (s / n)) = (n - s) * Real.exp (s / n) := by
          field_simp [hn_pos.ne']
        have h_rhs_eq : (n : ℝ) * ((1 + s / n) * Real.exp (-(s / n))) = (n + s) * Real.exp (-s / n) := by
          have : -(s / n) = -s / n := by ring
          rw [this]
          field_simp [hn_pos.ne']
        rw [h_lhs_eq, h_rhs_eq] at this
        exact this
      have h_lhs_pos : 0 ≤ (n - s) * Real.exp (s / n) :=
        mul_nonneg (sub_nonneg.mpr hs.2.le) (Real.exp_pos _).le
      have h_pow : ((n - s) * Real.exp (s / n)) ^ n < ((n + s) * Real.exp (-s / n)) ^ n :=
        pow_lt_pow_left₀ h_mul h_lhs_pos hn0
      rw [mul_pow, mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul] at h_pow
      have h_mul1 : (n : ℝ) * (s / n) = s := mul_div_cancel₀ s hn_pos.ne'
      have h_mul2 : (n : ℝ) * (-s / n) = -s := mul_div_cancel₀ (-s) hn_pos.ne'
      rw [h_mul1, h_mul2] at h_pow
      have h_exp_n := mul_lt_mul_of_pos_right h_pow (Real.exp_pos (-n))
      rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add] at h_exp_n
      have h_e1 : s + -n = -(n - s) := by ring
      have h_e2 : -s + -n = -(n + s) := by ring
      rw [h_e1, h_e2] at h_exp_n
      exact h_exp_n
    have h_pt_le : ∀ s ∈ Ioc (0 : ℝ) n,
        (n - s) ^ n * Real.exp (-(n - s)) ≤ (n + s) ^ n * Real.exp (-(n + s)) := by
      intro s hs
      by_cases hsn : s = n
      · subst hsn; simp only [sub_self, zero_pow hn0, zero_mul]; positivity
      · exact (h_pt_lt s ⟨hs.1, lt_of_le_of_ne hs.2 hsn⟩).le
    have h_pt_strict := h_pt_lt ((n : ℝ) / 2) ⟨half_pos hn_pos, half_lt_self hn_pos⟩
    exact intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hn_pos
      (by fun_prop) (by fun_prop) h_pt_le ⟨(n : ℝ) / 2, ⟨(half_pos hn_pos).le, (half_lt_self hn_pos).le⟩, h_pt_strict⟩
  rw [h_int1, h_int2] at h_int_lt
  have h_pos_2n : 0 < Real.exp (-(2 * n)) * F (2 * n) := mul_pos (Real.exp_pos _) hF_2n_pos
  have h_half : 1 < 2 * (Real.exp (-n) * F n) := by linarith
  have h_exp_pos : 0 < Real.exp n / 2 := by positivity
  have h_res := mul_lt_mul_of_pos_right h_half h_exp_pos
  have h_lhs_id : 1 * (Real.exp n / 2) = Real.exp n / 2 := one_mul _
  have h_rhs_id : 2 * (Real.exp (-n) * F n) * (Real.exp n / 2) = F n := by
    rw [show 2 * (Real.exp (-n) * F n) * (Real.exp n / 2) = (Real.exp (-n) * Real.exp n) * F n by ring]
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  linarith

end Thsis.Unit104

