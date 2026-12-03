import Statements.PutnamBench.Putnam1980A5

open PutnamBench

namespace Thsis.Unit129

private lemma degree_iterate_derivative_lt {P : Polynomial ℝ} (hP : 0 < P.degree) {m : ℕ} (hm : 1 ≤ m) :
    (Polynomial.derivative^[m] P).degree < P.degree := by
  induction m, hm using Nat.le_induction with
  | base =>
    simp only [Function.iterate_one]
    exact Polynomial.degree_derivative_lt (Polynomial.ne_zero_of_degree_gt hP)
  | succ k hk ih =>
    rw [Function.iterate_succ_apply']
    exact lt_of_le_of_lt Polynomial.degree_derivative_le ih

/-- Unit 129: PutnamBench.putnam_1980_a5 (Putnam 1980 A5). Prove exactly this statement; do not change it. -/
theorem proof (P : Polynomial ℝ)
    (Pnonconst : P.degree > 0) :
    Set.Finite {x : ℝ |
      0 = (∫ t in (0)..x, P.eval t * Real.sin t) ∧
      0 = (∫ t in (0)..x, P.eval t * Real.cos t)} := by
  let N : ℕ := P.natDegree + 1
  let D : Polynomial ℝ → Polynomial ℝ := Polynomial.derivative
  let Q : Polynomial ℝ := ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k • (D^[2 * k] P)
  have hN_pos : 1 ≤ N := Nat.succ_le_succ (Nat.zero_le _)
  have hQ_eq : Q + D (D Q) = P := by
    have hDD : D (D Q) = ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k • (D^[2 * k + 2] P) := by
      dsimp [Q, D]
      simp only [map_sum, map_smul]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [← Function.iterate_succ_apply' Polynomial.derivative (2 * k) P,
          ← Function.iterate_succ_apply' Polynomial.derivative (2 * k + 1) P]
      rfl
    have h_zero : D^[2 * P.natDegree + 2] P = 0 := by
      apply Polynomial.iterate_derivative_eq_zero
      omega
    have h_split1 : Q = (∑ k ∈ Finset.range P.natDegree, (-1 : ℝ) ^ (k + 1) • (D^[2 * (k + 1)] P)) + P := by
      dsimp [Q, N]
      rw [Finset.sum_range_succ']
      simp
    have h_split2 : D (D Q) = (∑ k ∈ Finset.range P.natDegree, (-1 : ℝ) ^ k • (D^[2 * (k + 1)] P)) +
        (-1 : ℝ) ^ P.natDegree • (D^[2 * P.natDegree + 2] P) := by
      rw [hDD]
      dsimp [N]
      rw [Finset.sum_range_succ]
      rfl
    have h_cancel : (∑ k ∈ Finset.range P.natDegree, (-1 : ℝ) ^ (k + 1) • (D^[2 * (k + 1)] P)) +
        (∑ k ∈ Finset.range P.natDegree, (-1 : ℝ) ^ k • (D^[2 * (k + 1)] P)) = 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero (fun k _ => ?_)
      rw [← add_smul, pow_succ, mul_neg_one, neg_add_cancel, zero_smul]
    nth_rw 1 [h_split1]
    rw [h_split2, h_zero, smul_zero, add_zero]
    calc (∑ k ∈ Finset.range P.natDegree, (-1 : ℝ) ^ (k + 1) • D^[2 * (k + 1)] P) + P +
          ∑ k ∈ Finset.range P.natDegree, (-1 : ℝ) ^ k • D^[2 * (k + 1)] P
        = ((∑ k ∈ Finset.range P.natDegree, (-1 : ℝ) ^ (k + 1) • D^[2 * (k + 1)] P) +
            ∑ k ∈ Finset.range P.natDegree, (-1 : ℝ) ^ k • D^[2 * (k + 1)] P) + P := by abel
      _ = 0 + P := by rw [h_cancel]
      _ = P := zero_add P
  have h_int_sin : ∀ x : ℝ, ∫ t in (0)..x, P.eval t * Real.sin t =
      -Q.eval x * Real.cos x + (D Q).eval x * Real.sin x + Q.eval 0 := by
    intro x
    let F_sin : ℝ → ℝ := fun t => -Q.eval t * Real.cos t + (D Q).eval t * Real.sin t
    have hderiv : ∀ t ∈ Set.uIcc 0 x, HasDerivAt F_sin (P.eval t * Real.sin t) t := by
      intro t _
      have h1 : HasDerivAt (fun t => -Q.eval t) (-(D Q).eval t) t := (Q.hasDerivAt t).neg
      have h2 : HasDerivAt (fun t => -Q.eval t * Real.cos t)
          (-(D Q).eval t * Real.cos t + -Q.eval t * (-Real.sin t)) t :=
        h1.mul (Real.hasDerivAt_cos t)
      have h3 : HasDerivAt (fun t => (D Q).eval t * Real.sin t)
          ((D (D Q)).eval t * Real.sin t + (D Q).eval t * Real.cos t) t :=
        ((D Q).hasDerivAt t).mul (Real.hasDerivAt_sin t)
      refine (h2.add h3).congr_deriv ?_
      have h_eval : Q.eval t + (D (D Q)).eval t = P.eval t := by
        rw [← Polynomial.eval_add, hQ_eq]
      calc -(D Q).eval t * Real.cos t + -Q.eval t * -Real.sin t +
            ((D (D Q)).eval t * Real.sin t + (D Q).eval t * Real.cos t)
          = (Q.eval t + (D (D Q)).eval t) * Real.sin t := by ring
        _ = P.eval t * Real.sin t := by rw [h_eval]
    have hint : IntervalIntegrable (fun t => P.eval t * Real.sin t) MeasureTheory.volume 0 x :=
      (P.continuous.mul Real.continuous_sin).intervalIntegrable 0 x
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    dsimp [F_sin]
    simp only [Real.cos_zero, Real.sin_zero, mul_one, mul_zero, add_zero]
    ring
  have h_int_cos : ∀ x : ℝ, ∫ t in (0)..x, P.eval t * Real.cos t =
      Q.eval x * Real.sin x + (D Q).eval x * Real.cos x - (D Q).eval 0 := by
    intro x
    let F_cos : ℝ → ℝ := fun t => Q.eval t * Real.sin t + (D Q).eval t * Real.cos t
    have hderiv : ∀ t ∈ Set.uIcc 0 x, HasDerivAt F_cos (P.eval t * Real.cos t) t := by
      intro t _
      have h1 : HasDerivAt (fun t => Q.eval t * Real.sin t)
          ((D Q).eval t * Real.sin t + Q.eval t * Real.cos t) t :=
        (Q.hasDerivAt t).mul (Real.hasDerivAt_sin t)
      have h2 : HasDerivAt (fun t => (D Q).eval t * Real.cos t)
          ((D (D Q)).eval t * Real.cos t + (D Q).eval t * (-Real.sin t)) t :=
        ((D Q).hasDerivAt t).mul (Real.hasDerivAt_cos t)
      refine (h1.add h2).congr_deriv ?_
      have h_eval : Q.eval t + (D (D Q)).eval t = P.eval t := by
        rw [← Polynomial.eval_add, hQ_eq]
      calc (D Q).eval t * Real.sin t + Q.eval t * Real.cos t +
            ((D (D Q)).eval t * Real.cos t + (D Q).eval t * -Real.sin t)
          = (Q.eval t + (D (D Q)).eval t) * Real.cos t := by ring
        _ = P.eval t * Real.cos t := by rw [h_eval]
    have hint : IntervalIntegrable (fun t => P.eval t * Real.cos t) MeasureTheory.volume 0 x :=
      (P.continuous.mul Real.continuous_cos).intervalIntegrable 0 x
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    dsimp [F_cos]
    simp only [Real.sin_zero, Real.cos_zero, mul_zero, mul_one, zero_add]
  have hQ_deg : Q.degree = P.degree := by
    have h_split1 : Q = P + ∑ k ∈ Finset.range P.natDegree, (-1 : ℝ) ^ (k + 1) • (D^[2 * (k + 1)] P) := by
      dsimp [Q, N]
      rw [Finset.sum_range_succ', add_comm]
      simp
    rw [h_split1]
    apply Polynomial.degree_add_eq_left_of_degree_lt
    apply lt_of_le_of_lt (Polynomial.degree_sum_le _ _)
    rw [Finset.sup_lt_iff (lt_trans (WithBot.bot_lt_coe 0) Pnonconst)]
    intro k _
    calc ((-1 : ℝ) ^ (k + 1) • (D^[2 * (k + 1)] P)).degree
        ≤ (D^[2 * (k + 1)] P).degree := Polynomial.degree_smul_le _ _
      _ < P.degree := degree_iterate_derivative_lt Pnonconst (by omega)
  let c0 : ℝ := Q.eval 0 ^ 2 + (D Q).eval 0 ^ 2
  let F : Polynomial ℝ := Q ^ 2 + (D Q) ^ 2 - Polynomial.C c0
  have hF_deg : 0 < F.degree := by
    have hQ_pos : 0 < Q.degree := by rw [hQ_deg]; exact Pnonconst
    have hQ_ne : Q ≠ 0 := Polynomial.ne_zero_of_degree_gt hQ_pos
    have hQ2_deg : (Q ^ 2).degree = 2 • Q.degree := by
      rw [sq, Polynomial.degree_mul, two_nsmul]
    have hDQ_lt : (D Q).degree < Q.degree := Polynomial.degree_derivative_lt hQ_ne
    have hDQ2_lt : ((D Q) ^ 2).degree < (Q ^ 2).degree := by
      by_cases hDQ : D Q = 0
      · rw [hDQ, sq, mul_zero, Polynomial.degree_zero, hQ2_deg, two_nsmul]
        exact lt_trans (WithBot.bot_lt_coe 0) (lt_of_lt_of_le hQ_pos (le_add_of_nonneg_left (le_of_lt hQ_pos)))
      · rw [sq, Polynomial.degree_mul, hQ2_deg, two_nsmul,
            Polynomial.degree_eq_natDegree hDQ, Polynomial.degree_eq_natDegree hQ_ne]
        rw [Polynomial.degree_eq_natDegree hDQ, Polynomial.degree_eq_natDegree hQ_ne] at hDQ_lt
        norm_cast at hDQ_lt ⊢
        omega
    have h_add_deg : (Q ^ 2 + (D Q) ^ 2).degree = (Q ^ 2).degree :=
      Polynomial.degree_add_eq_left_of_degree_lt hDQ2_lt
    have hC_lt : (Polynomial.C c0).degree < (Q ^ 2 + (D Q) ^ 2).degree := by
      rw [h_add_deg, hQ2_deg]
      refine lt_of_le_of_lt Polynomial.degree_C_le ?_
      have : (0 : WithBot ℕ) < Q.degree := hQ_pos
      rw [two_nsmul]
      exact lt_of_lt_of_le hQ_pos (le_add_of_nonneg_left (le_of_lt hQ_pos))
    have hF_eq_deg : F.degree = (Q ^ 2).degree := by
      dsimp [F]
      rw [Polynomial.degree_sub_eq_left_of_degree_lt hC_lt, h_add_deg]
    rw [hF_eq_deg, hQ2_deg, two_nsmul]
    exact lt_of_lt_of_le hQ_pos (le_add_of_nonneg_left (le_of_lt hQ_pos))
  have hF_ne : F ≠ 0 := Polynomial.ne_zero_of_degree_gt hF_deg
  have h_sub : {x : ℝ | 0 = (∫ t in (0)..x, P.eval t * Real.sin t) ∧
      0 = (∫ t in (0)..x, P.eval t * Real.cos t)} ⊆ (F.roots.toFinset : Set ℝ) := by
    intro x ⟨hx1, hx2⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hF_ne, Polynomial.IsRoot]
    rw [h_int_sin] at hx1
    rw [h_int_cos] at hx2
    have h1 : Q.eval x * Real.cos x - (D Q).eval x * Real.sin x = Q.eval 0 := by linarith
    have h2 : Q.eval x * Real.sin x + (D Q).eval x * Real.cos x = (D Q).eval 0 := by linarith
    have h_sq : (Q.eval x * Real.cos x - (D Q).eval x * Real.sin x) ^ 2 +
        (Q.eval x * Real.sin x + (D Q).eval x * Real.cos x) ^ 2 = c0 := by
      rw [h1, h2]
    have h_trig : (Q.eval x * Real.cos x - (D Q).eval x * Real.sin x) ^ 2 +
        (Q.eval x * Real.sin x + (D Q).eval x * Real.cos x) ^ 2 =
        Q.eval x ^ 2 + (D Q).eval x ^ 2 := by
      have hsc : Real.sin x ^ 2 + Real.cos x ^ 2 = 1 := Real.sin_sq_add_cos_sq x
      calc (Q.eval x * Real.cos x - (D Q).eval x * Real.sin x) ^ 2 +
            (Q.eval x * Real.sin x + (D Q).eval x * Real.cos x) ^ 2
          = (Q.eval x ^ 2 + (D Q).eval x ^ 2) * (Real.sin x ^ 2 + Real.cos x ^ 2) := by ring
        _ = Q.eval x ^ 2 + (D Q).eval x ^ 2 := by rw [hsc, mul_one]
    dsimp [F]
    simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_C]
    linarith
  exact (F.roots.toFinset.finite_toSet).subset h_sub

end Thsis.Unit129
