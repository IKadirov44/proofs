import Statements.PutnamBench.Putnam1962A4

open PutnamBench

namespace Thsis.Unit3

/-- Unit 3: PutnamBench.putnam_1962_a4 (Putnam 1962 A4). Prove exactly this statement; do not change it. -/
theorem proof (f : ℝ → ℝ)
(a b : ℝ)
(hdiff : Differentiable ℝ f ∧ (Differentiable ℝ (deriv f)))
(hfabs : ∀ x ∈ Set.Icc a b, |f x| ≤ 1)
(hfppabs : ∀ x ∈ Set.Icc a b, |(iteratedDeriv 2 f) x| ≤ 1)
(hlen2 : b - a ≥ 2)
: ∀ x ∈ Set.Icc a b, |(iteratedDeriv 1 f) x| ≤ 2 := by
  have h1_eq : iteratedDeriv 1 f = deriv f := iteratedDeriv_one
  have h2_eq : iteratedDeriv 2 f = deriv (deriv f) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  rw [h1_eq]
  rw [h2_eq] at hfppabs
  have hlip : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, |deriv f t - deriv f s| ≤ |t - s| := by
    intro s hs t ht
    have hnorm := Convex.norm_image_sub_le_of_norm_deriv_le
      (f := deriv f) (s := Set.Icc a b) (C := 1)
      (fun z _ => hdiff.2 z)
      (fun z hz => by simpa [Real.norm_eq_abs] using hfppabs z hz)
      (convex_Icc a b) hs ht
    simpa [Real.norm_eq_abs, one_mul] using hnorm
  intro x hx
  have huv : ∃ u v : ℝ, u ∈ Set.Icc a b ∧ v ∈ Set.Icc a b ∧ u ≤ x ∧ x ≤ v ∧ v - u = 2 := by
    by_cases hxb : x ≤ b - 2
    · exact ⟨x, x + 2, hx, ⟨by linarith [hx.1], by linarith⟩, le_rfl, by linarith, by ring⟩
    · exact ⟨b - 2, b, ⟨by linarith, by linarith⟩, ⟨by linarith, le_rfl⟩, by linarith, hx.2, by ring⟩
  rcases huv with ⟨u, v, hu, hv, hux, hxv, hvu⟩
  let g : ℝ → ℝ := fun t => f t - f x - deriv f x * (t - x) - (1 / 2) * (t - x) ^ 2
  let h : ℝ → ℝ := fun t => f t - f x - deriv f x * (t - x) + (1 / 2) * (t - x) ^ 2
  have hg_deriv : ∀ t, HasDerivAt g (deriv f t - deriv f x - (t - x)) t := by
    intro t
    have h1 : HasDerivAt f (deriv f t) t := (hdiff.1 t).hasDerivAt
    have h2 : HasDerivAt (fun t => t - x) 1 t := (hasDerivAt_id t).sub_const x
    have h3 : HasDerivAt (fun t => deriv f x * (t - x)) (deriv f x * 1) t := h2.const_mul (deriv f x)
    have h4 : HasDerivAt (fun t => (1 / 2 : ℝ) * (t - x) ^ 2) ((1 / 2 : ℝ) * (2 * (t - x) ^ 1 * 1)) t := by
      have := h2.pow 2
      simpa using this.const_mul (1 / 2 : ℝ)
    have h5 : HasDerivAt g (deriv f t - deriv f x * 1 - (1 / 2 : ℝ) * (2 * (t - x) ^ 1 * 1)) t :=
      ((h1.sub_const (f x)).sub h3).sub h4
    rwa [show deriv f t - deriv f x * 1 - (1 / 2 : ℝ) * (2 * (t - x) ^ 1 * 1) =
        deriv f t - deriv f x - (t - x) by ring] at h5
  have hh_deriv : ∀ t, HasDerivAt h (deriv f t - deriv f x + (t - x)) t := by
    intro t
    have h1 : HasDerivAt f (deriv f t) t := (hdiff.1 t).hasDerivAt
    have h2 : HasDerivAt (fun t => t - x) 1 t := (hasDerivAt_id t).sub_const x
    have h3 : HasDerivAt (fun t => deriv f x * (t - x)) (deriv f x * 1) t := h2.const_mul (deriv f x)
    have h4 : HasDerivAt (fun t => (1 / 2 : ℝ) * (t - x) ^ 2) ((1 / 2 : ℝ) * (2 * (t - x) ^ 1 * 1)) t := by
      have := h2.pow 2
      simpa using this.const_mul (1 / 2 : ℝ)
    have h5 : HasDerivAt h (deriv f t - deriv f x * 1 + (1 / 2 : ℝ) * (2 * (t - x) ^ 1 * 1)) t :=
      ((h1.sub_const (f x)).sub h3).add h4
    rwa [show deriv f t - deriv f x * 1 + (1 / 2 : ℝ) * (2 * (t - x) ^ 1 * 1) =
        deriv f t - deriv f x + (t - x) by ring] at h5
  have hgv : g v ≤ g x := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc x v)
    · exact (fun t _ => (hg_deriv t).differentiableAt.continuousAt.continuousWithinAt)
    · exact (fun t _ => (hg_deriv t).differentiableAt.differentiableWithinAt)
    · intro t ht
      have ht' := interior_subset ht
      rw [(hg_deriv t).deriv]
      have ht_ab : t ∈ Set.Icc a b := ⟨by linarith [hx.1, ht'.1], by linarith [hv.2, ht'.2]⟩
      have hbd := hlip x hx t ht_ab
      rw [abs_of_nonneg (by linarith [ht'.1] : 0 ≤ t - x)] at hbd
      linarith [(abs_le.mp hbd).2]
    · exact ⟨le_rfl, hxv⟩
    · exact ⟨hxv, le_rfl⟩
    · exact hxv
  have hhv : h x ≤ h v := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc x v)
    · exact (fun t _ => (hh_deriv t).differentiableAt.continuousAt.continuousWithinAt)
    · exact (fun t _ => (hh_deriv t).differentiableAt.differentiableWithinAt)
    · intro t ht
      have ht' := interior_subset ht
      rw [(hh_deriv t).deriv]
      have ht_ab : t ∈ Set.Icc a b := ⟨by linarith [hx.1, ht'.1], by linarith [hv.2, ht'.2]⟩
      have hbd := hlip x hx t ht_ab
      rw [abs_of_nonneg (by linarith [ht'.1] : 0 ≤ t - x)] at hbd
      linarith [(abs_le.mp hbd).1]
    · exact ⟨le_rfl, hxv⟩
    · exact ⟨hxv, le_rfl⟩
    · exact hxv
  have hgu : g u ≤ g x := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc u x)
    · exact (fun t _ => (hg_deriv t).differentiableAt.continuousAt.continuousWithinAt)
    · exact (fun t _ => (hg_deriv t).differentiableAt.differentiableWithinAt)
    · intro t ht
      have ht' := interior_subset ht
      rw [(hg_deriv t).deriv]
      have ht_ab : t ∈ Set.Icc a b := ⟨by linarith [hu.1, ht'.1], by linarith [hx.2, ht'.2]⟩
      have hbd := hlip x hx t ht_ab
      rw [abs_of_nonpos (by linarith [ht'.2] : t - x ≤ 0)] at hbd
      linarith [(abs_le.mp hbd).1]
    · exact ⟨le_rfl, hux⟩
    · exact ⟨hux, le_rfl⟩
    · exact hux
  have hhu : h x ≤ h u := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc u x)
    · exact (fun t _ => (hh_deriv t).differentiableAt.continuousAt.continuousWithinAt)
    · exact (fun t _ => (hh_deriv t).differentiableAt.differentiableWithinAt)
    · intro t ht
      have ht' := interior_subset ht
      rw [(hh_deriv t).deriv]
      have ht_ab : t ∈ Set.Icc a b := ⟨by linarith [hu.1, ht'.1], by linarith [hx.2, ht'.2]⟩
      have hbd := hlip x hx t ht_ab
      rw [abs_of_nonpos (by linarith [ht'.2] : t - x ≤ 0)] at hbd
      linarith [(abs_le.mp hbd).2]
    · exact ⟨le_rfl, hux⟩
    · exact ⟨hux, le_rfl⟩
    · exact hux
  have hgx0 : g x = 0 := by dsimp [g]; ring
  have hhx0 : h x = 0 := by dsimp [h]; ring
  rw [hgx0] at hgv hgu
  rw [hhx0] at hhv hhu
  dsimp [g, h] at hgv hgu hhv hhu
  have hfu := abs_le.mp (hfabs u hu)
  have hfv := abs_le.mp (hfabs v hv)
  have hsq : (v - x) ^ 2 + (u - x) ^ 2 ≤ 4 := by
    have h1 : 0 ≤ v - x := by linarith
    have h2 : 0 ≤ x - u := by linarith
    nlinarith
  have hlin : deriv f x * (v - x) - deriv f x * (u - x) = 2 * deriv f x := by
    calc deriv f x * (v - x) - deriv f x * (u - x) = deriv f x * (v - u) := by ring
      _ = 2 * deriv f x := by rw [hvu]; ring
  rw [abs_le]
  constructor <;> linarith

end Thsis.Unit3

