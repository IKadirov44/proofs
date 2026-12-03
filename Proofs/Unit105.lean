import Statements.PutnamBench.Putnam1975A5

open Polynomial Real Complex
open PutnamBench

namespace Thsis.Unit105

/-- Unit 105: PutnamBench.putnam_1975_a5 (Putnam 1975 A5). Prove exactly this statement; do not change it. -/
theorem proof (I : Interval ℝ)
(f y1 y2 : ℝ → ℝ)
(hfcont : Continuous f)
(hycdiff : ContDiff ℝ 2 y1 ∧ ContDiff ℝ 2 y2)
(hy1sol : ∀ x : ℝ, iteratedDeriv 2 y1 x = (f x) * (y1 x))
(hy2sol : ∀ x : ℝ, iteratedDeriv 2 y2 x = (f x) * (y2 x))
(hylinindep : ∀ c1 c2 : ℝ, (∀ x : ℝ, c1 * y1 x + c2 * y2 x = 0) → (c1 = 0 ∧ c2 = 0))
(hyI : ∀ x ∈ I, y1 x > 0 ∧ y2 x > 0)
: ∃ c : ℝ, c > 0 ∧ (let z : ℝ → ℝ := fun x => c * Real.sqrt ((y1 x) * (y2 x)); ∀ x ∈ I, iteratedDeriv 2 z x + 1/(z x)^3 = (f x) * (z x)) := by
  have hy1_d1 : Differentiable ℝ y1 := hycdiff.1.differentiable (by norm_num)
  have hy2_d1 : Differentiable ℝ y2 := hycdiff.2.differentiable (by norm_num)
  have hy1_cd1 : ContDiff ℝ 1 (deriv y1) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) y1 by norm_num; exact hycdiff.1)).2.2
  have hy2_cd1 : ContDiff ℝ 1 (deriv y2) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) y2 by norm_num; exact hycdiff.2)).2.2
  have hy1'_d1 : Differentiable ℝ (deriv y1) := hy1_cd1.differentiable (by norm_num)
  have hy2'_d1 : Differentiable ℝ (deriv y2) := hy2_cd1.differentiable (by norm_num)
  have hy1_d2 : ∀ x, deriv (deriv y1) x = f x * y1 x := fun x => by
    rw [← iteratedDeriv_one, ← iteratedDeriv_succ', hy1sol x]
  have hy2_d2 : ∀ x, deriv (deriv y2) x = f x * y2 x := fun x => by
    rw [← iteratedDeriv_one, ← iteratedDeriv_succ', hy2sol x]
  let W : ℝ → ℝ := fun x => y1 x * deriv y2 x - deriv y1 x * y2 x
  have hW_deriv : ∀ x, HasDerivAt W 0 x := by
    intro x
    have hd1 : HasDerivAt y1 (deriv y1 x) x := (hy1_d1 x).hasDerivAt
    have hd2 : HasDerivAt y2 (deriv y2 x) x := (hy2_d1 x).hasDerivAt
    have hd1' : HasDerivAt (deriv y1) (f x * y1 x) x := by
      rw [← hy1_d2 x]; exact (hy1'_d1 x).hasDerivAt
    have hd2' : HasDerivAt (deriv y2) (f x * y2 x) x := by
      rw [← hy2_d2 x]; exact (hy2'_d1 x).hasDerivAt
    have hW' := (hd1.mul hd2').sub (hd1'.mul hd2)
    have h0 : deriv y1 x * deriv y2 x + y1 x * (f x * y2 x) -
        (f x * y1 x * y2 x + deriv y1 x * deriv y2 x) = 0 := by ring
    exact h0 ▸ hW'
  have hW_const : ∀ x y, W x = W y :=
    fun x y => is_const_of_deriv_eq_zero (fun t => (hW_deriv t).differentiableAt)
      (fun t => (hW_deriv t).deriv) x y
  by_cases hI : (I : Set ℝ).Nonempty
  · obtain ⟨x₀, hx₀⟩ := hI
    have hx₀_pos : 0 < y1 x₀ ∧ 0 < y2 x₀ := hyI x₀ hx₀
    have hW_ne : W x₀ ≠ 0 := by
      intro hW0
      let u : ℝ → ℝ := fun x => y2 x₀ * y1 x - y1 x₀ * y2 x
      have hu_d1 : Differentiable ℝ u := (hy1_d1.const_mul _).sub (hy2_d1.const_mul _)
      have hu_deriv : ∀ x, deriv u x = y2 x₀ * deriv y1 x - y1 x₀ * deriv y2 x := fun x => by
        have h := ((hy1_d1 x).hasDerivAt.const_mul (y2 x₀)).sub ((hy2_d1 x).hasDerivAt.const_mul (y1 x₀))
        exact h.deriv
      have hu'_d1 : Differentiable ℝ (deriv u) := by
        have heq : deriv u = fun x => y2 x₀ * deriv y1 x - y1 x₀ * deriv y2 x := funext hu_deriv
        rw [heq]
        exact (hy1'_d1.const_mul _).sub (hy2'_d1.const_mul _)
      have hu_d2 : ∀ x, deriv (deriv u) x = f x * u x := fun x => by
        have heq : deriv u = fun t => y2 x₀ * deriv y1 t - y1 x₀ * deriv y2 t := funext hu_deriv
        rw [heq]
        have h1 : HasDerivAt (deriv y1) (f x * y1 x) x := by rw [← hy1_d2 x]; exact (hy1'_d1 x).hasDerivAt
        have h2 : HasDerivAt (deriv y2) (f x * y2 x) x := by rw [← hy2_d2 x]; exact (hy2'_d1 x).hasDerivAt
        have h := (h1.const_mul (y2 x₀)).sub (h2.const_mul (y1 x₀))
        have hd_eq : deriv (fun t => y2 x₀ * deriv y1 t - y1 x₀ * deriv y2 t) x =
            y2 x₀ * (f x * y1 x) - y1 x₀ * (f x * y2 x) := h.deriv
        rw [hd_eq]
        dsimp only [u]
        ring
      have hu_x0 : u x₀ = 0 := by dsimp only [u]; ring
      have hu'_x0 : deriv u x₀ = 0 := by
        rw [hu_deriv x₀]
        dsimp only [W] at hW0
        linarith
      let E : ℝ → ℝ := fun x => u x ^ 2 + (deriv u x) ^ 2
      have hE_x0 : E x₀ = 0 := by dsimp only [E]; rw [hu_x0, hu'_x0]; norm_num
      have hE_d : ∀ x, HasDerivAt E (2 * (1 + f x) * u x * deriv u x) x := fun x => by
        have h1 : HasDerivAt (fun t => u t ^ 2) (2 * u x ^ 1 * deriv u x) x :=
          (hu_d1 x).hasDerivAt.pow 2
        have h2 : HasDerivAt (fun t => (deriv u t) ^ 2) (2 * (deriv u x) ^ 1 * (f x * u x)) x := by
          have hd : HasDerivAt (deriv u) (f x * u x) x := by rw [← hu_d2 x]; exact (hu'_d1 x).hasDerivAt
          exact hd.pow 2
        have heq_d : 2 * u x ^ 1 * deriv u x + 2 * (deriv u x) ^ 1 * (f x * u x) =
            2 * (1 + f x) * u x * deriv u x := by ring
        exact heq_d ▸ h1.add h2
      have hu_zero : ∀ x : ℝ, u x = 0 := by
        intro x
        let a := min x x₀
        let b := max x x₀
        have hab : a ≤ b := min_le_max
        have hcompact : IsCompact (Set.Icc a b) := isCompact_Icc
        obtain ⟨M0, hM0⟩ := hcompact.bddAbove_image hfcont.abs.continuousOn
        let K : ℝ := 1 + max M0 0
        have hK_pos : 0 < K := by positivity
        have hM_bound : ∀ t ∈ Set.Icc a b, |f t| ≤ max M0 0 := fun t ht =>
          le_trans (hM0 ⟨t, ht, rfl⟩) (le_max_left _ _)
        have hE_bound : ∀ t ∈ Set.Icc a b, |2 * (1 + f t) * u t * deriv u t| ≤ K * E t := by
          intro t ht
          have hft := hM_bound t ht
          have h1f : |1 + f t| ≤ K := by
            calc |1 + f t| ≤ |1| + |f t| := abs_add_le 1 (f t)
              _ = 1 + |f t| := by norm_num
              _ ≤ 1 + max M0 0 := by linarith
          have h2uv : |2 * u t * deriv u t| ≤ E t := by
            dsimp only [E]
            rw [abs_mul, abs_mul, abs_two]
            have hsq1 : (|u t| - |deriv u t|) ^ 2 ≥ 0 := sq_nonneg _
            have hsq2 : |u t| ^ 2 = u t ^ 2 := sq_abs _
            have hsq3 : |deriv u t| ^ 2 = (deriv u t) ^ 2 := sq_abs _
            nlinarith
          calc |2 * (1 + f t) * u t * deriv u t|
              = |1 + f t| * |2 * u t * deriv u t| := by rw [← abs_mul]; congr 1; ring
            _ ≤ K * E t := mul_le_mul h1f h2uv (abs_nonneg _) hK_pos.le
        have hE_nonneg : ∀ t, 0 ≤ E t := fun t => by dsimp only [E]; positivity
        have hE_cont : Continuous E := (hu_d1.continuous.pow 2).add (hu'_d1.continuous.pow 2)
        have hE_le_right : ∀ t ∈ Set.Icc x₀ b, E t = 0 := by
          let g : ℝ → ℝ := fun t => Real.exp (-K * t) * E t
          have hg_deriv : ∀ t, HasDerivAt g (Real.exp (-K * t) * (2 * (1 + f t) * u t * deriv u t - K * E t)) t := by
            intro t
            have hexp : HasDerivAt (fun s => Real.exp (-K * s)) (Real.exp (-K * t) * (-K)) t := by
              have hlin : HasDerivAt (fun s => -K * s) (-K) t := by
                simpa using (hasDerivAt_id t).const_mul (-K)
              exact hlin.exp
            have hmul := hexp.mul (hE_d t)
            have heq_d : Real.exp (-K * t) * (-K) * E t +
                Real.exp (-K * t) * (2 * (1 + f t) * u t * deriv u t) =
                Real.exp (-K * t) * (2 * (1 + f t) * u t * deriv u t - K * E t) := by ring
            exact heq_d ▸ hmul
          have hg_anti : AntitoneOn g (Set.Icc x₀ b) := by
            apply antitoneOn_of_deriv_nonpos (convex_Icc x₀ b)
            · exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id')).mul hE_cont).continuousOn
            · exact fun t _ => (hg_deriv t).differentiableAt.differentiableWithinAt
            · intro t ht
              rw [(hg_deriv t).deriv]
              have ht' := interior_subset ht
              have ht_ab : t ∈ Set.Icc a b := ⟨le_trans (min_le_right x x₀) ht'.1, ht'.2⟩
              have hb := (abs_le.mp (hE_bound t ht_ab)).2
              exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
          intro t ht
          have hle : g t ≤ g x₀ := hg_anti ⟨le_rfl, le_max_right x x₀⟩ ht ht.1
          have hg0 : g x₀ = 0 := by dsimp only [g]; rw [hE_x0, mul_zero]
          rw [hg0] at hle
          have hle' : E t ≤ 0 := nonpos_of_mul_nonpos_right hle (Real.exp_pos _)
          linarith [hE_nonneg t]
        have hE_le_left : ∀ t ∈ Set.Icc a x₀, E t = 0 := by
          let g : ℝ → ℝ := fun t => Real.exp (K * t) * E t
          have hg_deriv : ∀ t, HasDerivAt g (Real.exp (K * t) * (2 * (1 + f t) * u t * deriv u t + K * E t)) t := by
            intro t
            have hexp : HasDerivAt (fun s => Real.exp (K * s)) (Real.exp (K * t) * K) t := by
              have hlin : HasDerivAt (fun s => K * s) K t := by
                simpa using (hasDerivAt_id t).const_mul K
              exact hlin.exp
            have hmul := hexp.mul (hE_d t)
            have heq_d : Real.exp (K * t) * K * E t +
                Real.exp (K * t) * (2 * (1 + f t) * u t * deriv u t) =
                Real.exp (K * t) * (2 * (1 + f t) * u t * deriv u t + K * E t) := by ring
            exact heq_d ▸ hmul
          have hg_mono : MonotoneOn g (Set.Icc a x₀) := by
            apply monotoneOn_of_deriv_nonneg (convex_Icc a x₀)
            · exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id')).mul hE_cont).continuousOn
            · exact fun t _ => (hg_deriv t).differentiableAt.differentiableWithinAt
            · intro t ht
              rw [(hg_deriv t).deriv]
              have ht' := interior_subset ht
              have ht_ab : t ∈ Set.Icc a b := ⟨ht'.1, le_trans ht'.2 (le_max_right x x₀)⟩
              have hb := (abs_le.mp (hE_bound t ht_ab)).1
              exact mul_nonneg (Real.exp_pos _).le (by linarith)
          intro t ht
          have hle : g t ≤ g x₀ := hg_mono ht ⟨min_le_right x x₀, le_rfl⟩ ht.2
          have hg0 : g x₀ = 0 := by dsimp only [g]; rw [hE_x0, mul_zero]
          rw [hg0] at hle
          have hle' : E t ≤ 0 := nonpos_of_mul_nonpos_right hle (Real.exp_pos _)
          linarith [hE_nonneg t]
        have hEx : E x = 0 := by
          by_cases hxx₀ : x₀ ≤ x
          · exact hE_le_right x ⟨hxx₀, le_max_left x x₀⟩
          · exact hE_le_left x ⟨min_le_left x x₀, (le_of_not_ge hxx₀)⟩
        dsimp only [E] at hEx
        nlinarith [sq_nonneg (u x), sq_nonneg (deriv u x)]
      have hlin := hylinindep (y2 x₀) (-y1 x₀) (fun x => by
        have := hu_zero x
        dsimp only [u] at this
        linarith)
      linarith [hx₀_pos.2, hlin.1]
    let c : ℝ := Real.sqrt (2 / |W x₀|)
    have hc_pos : 0 < c := Real.sqrt_pos.mpr (div_pos (by norm_num) (abs_pos.mpr hW_ne))
    refine ⟨c, hc_pos, ?_⟩
    intro z x hx
    have hx_pos : 0 < y1 x ∧ 0 < y2 x := hyI x hx
    let p : ℝ → ℝ := fun t => y1 t * y2 t
    have hp_pos : 0 < p x := mul_pos hx_pos.1 hx_pos.2
    have hp_d1 : ∀ t, HasDerivAt p (deriv y1 t * y2 t + y1 t * deriv y2 t) t := fun t =>
      (hy1_d1 t).hasDerivAt.mul (hy2_d1 t).hasDerivAt
    have hp'_d1 : ∀ t, HasDerivAt (deriv p)
        (f t * y1 t * y2 t + 2 * deriv y1 t * deriv y2 t + y1 t * (f t * y2 t)) t := by
      intro t
      have heq : deriv p = fun s => deriv y1 s * y2 s + y1 s * deriv y2 s := funext fun s => (hp_d1 s).deriv
      rw [heq]
      have hd1' : HasDerivAt (deriv y1) (f t * y1 t) t := by rw [← hy1_d2 t]; exact (hy1'_d1 t).hasDerivAt
      have hd2' : HasDerivAt (deriv y2) (f t * y2 t) t := by rw [← hy2_d2 t]; exact (hy2'_d1 t).hasDerivAt
      have hadd := (hd1'.mul (hy2_d1 t).hasDerivAt).add ((hy1_d1 t).hasDerivAt.mul hd2')
      have heq_d : f t * y1 t * y2 t + deriv y1 t * deriv y2 t +
          (deriv y1 t * deriv y2 t + y1 t * (f t * y2 t)) =
          f t * y1 t * y2 t + 2 * deriv y1 t * deriv y2 t + y1 t * (f t * y2 t) := by ring
      exact heq_d ▸ hadd
    have hp_ev : ∀ᶠ t in nhds x, 0 < p t :=
      (hy1_d1.continuous.mul hy2_d1.continuous).continuousAt.eventually (lt_mem_nhds hp_pos)
    have hz_deriv_ev : ∀ᶠ t in nhds x, deriv z t = c * deriv p t / (2 * Real.sqrt (p t)) := by
      filter_upwards [hp_ev] with t ht
      have hsq : HasDerivAt (fun s => Real.sqrt (p s)) (deriv p t / (2 * Real.sqrt (p t))) t :=
        (hp_d1 t).deriv ▸ (hp_d1 t).sqrt ht.ne'
      have hz_d : HasDerivAt z (c * (deriv p t / (2 * Real.sqrt (p t)))) t := by
        dsimp only [z]
        exact hsq.const_mul c
      rw [hz_d.deriv]
      ring
    have hz_d2_eq : iteratedDeriv 2 z x =
        deriv (fun t => c * deriv p t / (2 * Real.sqrt (p t))) x := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact Filter.EventuallyEq.deriv_eq hz_deriv_ev
    have hp_d2_val : deriv (deriv p) x = 2 * f x * p x + 2 * deriv y1 x * deriv y2 x := by
      rw [(hp'_d1 x).deriv]
      dsimp only [p]
      ring
    have hnum_d : HasDerivAt (fun t => c * deriv p t) (c * deriv (deriv p) x) x :=
      (hp'_d1 x).differentiableAt.hasDerivAt.const_mul c
    have hden_d : HasDerivAt (fun t => 2 * Real.sqrt (p t))
        (2 * (deriv p x / (2 * Real.sqrt (p x)))) x :=
      ((hp_d1 x).deriv ▸ (hp_d1 x).sqrt hp_pos.ne').const_mul 2
    have hden_ne : 2 * Real.sqrt (p x) ≠ 0 := by positivity
    have hquot : HasDerivAt (fun t => c * deriv p t / (2 * Real.sqrt (p t)))
        ((c * deriv (deriv p) x * (2 * Real.sqrt (p x)) -
          (c * deriv p x) * (2 * (deriv p x / (2 * Real.sqrt (p x))))) /
          (2 * Real.sqrt (p x)) ^ 2) x :=
      hnum_d.div hden_d hden_ne
    rw [hz_d2_eq, hquot.deriv]
    have hsqrt_sq : Real.sqrt (p x) ^ 2 = p x := Real.sq_sqrt hp_pos.le
    have hsqrt_ne : Real.sqrt (p x) ≠ 0 := (Real.sqrt_pos.mpr hp_pos).ne'
    have hc_sq : c ^ 2 = 2 / |W x₀| := Real.sq_sqrt (div_pos (by norm_num) (abs_pos.mpr hW_ne)).le
    have hc4 : c ^ 4 * W x ^ 2 = 4 := by
      rw [show c ^ 4 = (c ^ 2) ^ 2 by ring, hc_sq, ← hW_const x x₀]
      have hW_abs : |W x| ^ 2 = W x ^ 2 := sq_abs _
      have hW_ne' : W x ≠ 0 := (hW_const x x₀).symm ▸ hW_ne
      field_simp [abs_ne_zero.mpr hW_ne']
      rw [hW_abs]
      ring
    have hW_id : 2 * p x * (2 * deriv y1 x * deriv y2 x) - (deriv p x) ^ 2 = - (W x) ^ 2 := by
      rw [(hp_d1 x).deriv]
      dsimp only [p, W]
      ring
    have hz_val : z x = c * Real.sqrt (p x) := rfl
    rw [hz_val, hp_d2_val]
    have h_eq : (c * (2 * f x * p x + 2 * deriv y1 x * deriv y2 x) * (2 * Real.sqrt (p x)) -
          c * deriv p x * (2 * (deriv p x / (2 * Real.sqrt (p x))))) / (2 * Real.sqrt (p x)) ^ 2 +
          1 / (c * Real.sqrt (p x)) ^ 3 = f x * (c * Real.sqrt (p x)) := by
      have hterm1 : c * deriv p x * (2 * (deriv p x / (2 * Real.sqrt (p x)))) =
          c * (deriv p x) ^ 2 / Real.sqrt (p x) := by
        field_simp [hsqrt_ne]
      rw [hterm1]
      field_simp [hsqrt_ne, hc_pos.ne']
      rw [hsqrt_sq, show Real.sqrt (p x) ^ 4 = (Real.sqrt (p x) ^ 2) ^ 2 by ring, hsqrt_sq]
      calc c ^ 4 * (2 ^ 2 * (f x * p x + deriv y1 x * deriv y2 x) * p x - deriv p x ^ 2) + 2 ^ 2
          = 4 * f x * c ^ 4 * p x ^ 2 + c ^ 4 * (2 * p x * (2 * deriv y1 x * deriv y2 x) - deriv p x ^ 2) + 4 := by ring
        _ = 4 * f x * c ^ 4 * p x ^ 2 - c ^ 4 * W x ^ 2 + 4 := by rw [hW_id]; ring
        _ = c ^ 4 * 2 ^ 2 * f x * p x ^ 2 := by rw [hc4]; ring
    exact h_eq
  · refine ⟨1, one_pos, ?_⟩
    intro z x hx
    exact absurd ⟨x, hx⟩ hI

end Thsis.Unit105

