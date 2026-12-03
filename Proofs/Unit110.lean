import Statements.PutnamBench.Putnam1976A6

open Polynomial
open PutnamBench

namespace Thsis.Unit110

private lemma unit110_core (f : ℝ → ℝ)
    (hfdiff : ContDiff ℝ 2 f)
    (hfbd : ∀ x : ℝ, |f x| ≤ 1)
    (hf0 : (f 0) ^ 2 + (deriv f 0) ^ 2 = 4)
    (hderiv0 : 0 < deriv f 0)
    (hpos : ∀ y : ℝ, 0 < f y + iteratedDeriv 2 f y) : False := by
  have hf_d1 : Differentiable ℝ f := hfdiff.differentiable (by norm_num)
  have hf_cd1 : ContDiff ℝ 1 (deriv f) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) f by norm_num; exact hfdiff)).2.2
  have hf'_d1 : Differentiable ℝ (deriv f) := hf_cd1.differentiable (by norm_num)
  have hf_d2 : ∀ x, deriv (deriv f) x = iteratedDeriv 2 f x := fun x => by
    rw [← iteratedDeriv_one, ← iteratedDeriv_succ']
  have hd0_gt1 : 1 < deriv f 0 := by
    have h0sq : (f 0) ^ 2 ≤ 1 := by
      have h1 := abs_le.mp (hfbd 0)
      nlinarith
    nlinarith
  have hderiv_gt1 : ∀ x : ℝ, 0 ≤ x → 1 < deriv f x := by
    intro x hx
    by_contra hle
    push Not at hle
    let S : Set ℝ := {t : ℝ | 0 ≤ t ∧ deriv f t ≤ 1}
    have hS_ne : S.Nonempty := ⟨x, hx, hle⟩
    have hS_bdd : BddBelow S := ⟨0, fun t ht => ht.1⟩
    have hS_closed : IsClosed S :=
      isClosed_Ici.inter (isClosed_Iic.preimage hf'_d1.continuous)
    let x₁ : ℝ := sInf S
    have hx₁_mem : x₁ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    have hx₁_pos : 0 < x₁ := by
      by_contra h0
      have hx₁_eq : x₁ = 0 := le_antisymm (le_of_not_gt h0) hx₁_mem.1
      have : deriv f 0 ≤ 1 := hx₁_eq ▸ hx₁_mem.2
      linarith
    have h_gt1_on : ∀ t ∈ Set.Ico 0 x₁, 1 < deriv f t := by
      intro t ht
      by_contra hnot
      push Not at hnot
      have ht_mem : t ∈ S := ⟨ht.1, hnot⟩
      have := csInf_le hS_bdd ht_mem
      linarith [ht.2]
    let g : ℝ → ℝ := fun t => (f t) ^ 2 + (deriv f t) ^ 2
    have hg_deriv : ∀ t, HasDerivAt g (2 * deriv f t * (f t + iteratedDeriv 2 f t)) t := fun t => by
      have h1 : HasDerivAt (fun s => (f s) ^ 2) (2 * f t ^ 1 * deriv f t) t :=
        (hf_d1 t).hasDerivAt.pow 2
      have h2 : HasDerivAt (fun s => (deriv f s) ^ 2) (2 * (deriv f t) ^ 1 * iteratedDeriv 2 f t) t := by
        have hd : HasDerivAt (deriv f) (iteratedDeriv 2 f t) t := by
          rw [← hf_d2 t]; exact (hf'_d1 t).hasDerivAt
        exact hd.pow 2
      have heq : 2 * f t ^ 1 * deriv f t + 2 * (deriv f t) ^ 1 * iteratedDeriv 2 f t =
          2 * deriv f t * (f t + iteratedDeriv 2 f t) := by ring
      exact heq ▸ h1.add h2
    have hg_mono : MonotoneOn g (Set.Icc 0 x₁) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 x₁)
      · exact ((hf_d1.continuous.pow 2).add (hf'_d1.continuous.pow 2)).continuousOn
      · exact fun t _ => (hg_deriv t).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [(hg_deriv t).deriv]
        have ht' : t ∈ Set.Ioo 0 x₁ := by simpa [interior_Icc] using ht
        have hdt : 1 < deriv f t := h_gt1_on t ⟨ht'.1.le, ht'.2⟩
        exact mul_nonneg (by linarith) (hpos t).le
    have hg_le : g 0 ≤ g x₁ := hg_mono ⟨le_rfl, hx₁_pos.le⟩ ⟨hx₁_pos.le, le_rfl⟩ hx₁_pos.le
    have hx₁_nonneg : 0 ≤ deriv f x₁ := by
      have h_ev : ∀ᶠ t in nhdsWithin x₁ (Set.Ico 0 x₁), 1 ≤ deriv f t := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        exact (h_gt1_on t ht).le
      have htend : Filter.Tendsto (deriv f) (nhdsWithin x₁ (Set.Ico 0 x₁)) (nhds (deriv f x₁)) :=
        hf'_d1.continuous.continuousAt.continuousWithinAt
      have hne : (nhdsWithin x₁ (Set.Ico 0 x₁)).NeBot := by
        rw [nhdsWithin_Ico_eq_nhdsLT hx₁_pos]
        infer_instance
      have : 1 ≤ deriv f x₁ := ge_of_tendsto htend h_ev
      linarith
    have hfx₁_sq : (f x₁) ^ 2 ≤ 1 := by
      have h1 := abs_le.mp (hfbd x₁)
      nlinarith
    have hdx₁_sq : (deriv f x₁) ^ 2 ≤ 1 := by
      nlinarith [hx₁_mem.2]
    dsimp only [g] at hg_le
    linarith
  let h : ℝ → ℝ := fun t => f t - t
  have hh_mono : MonotoneOn h (Set.Icc 0 3) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 3)
    · exact (hf_d1.continuous.sub continuous_id).continuousOn
    · exact fun t _ => ((hf_d1 t).sub (differentiableAt_id)).differentiableWithinAt
    · intro t ht
      have ht' : t ∈ Set.Ioo 0 3 := by simpa [interior_Icc] using ht
      have hd : HasDerivAt h (deriv f t - 1) t := (hf_d1 t).hasDerivAt.sub (hasDerivAt_id t)
      rw [hd.deriv]
      linarith [hderiv_gt1 t ht'.1.le]
  have hh_le : h 0 ≤ h 3 := hh_mono ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num)
  have hf0_ge : -1 ≤ f 0 := (abs_le.mp (hfbd 0)).1
  have hf3_le : f 3 ≤ 1 := (abs_le.mp (hfbd 3)).2
  dsimp only [h] at hh_le
  linarith

/-- Unit 110: PutnamBench.putnam_1976_a6 (Putnam 1976 A6). Prove exactly this statement; do not change it. -/
theorem proof (f : ℝ → ℝ)
(hfdiff : ContDiff ℝ 2 f)
(hfbd : ∀ x : ℝ, |f x| ≤ 1)
(hf0 : (f 0)^2 + (deriv f 0)^2 = 4)
: ∃ y : ℝ, (f y) + (iteratedDeriv 2 f y) = 0 := by
  by_contra hnone
  push Not at hnone
  have hf_cd1 : ContDiff ℝ 1 (deriv f) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) f by norm_num; exact hfdiff)).2.2
  have hf_d2_cont : Continuous (iteratedDeriv 2 f) := by
    have heq : iteratedDeriv 2 f = deriv (deriv f) := by
      ext x; rw [← iteratedDeriv_one, ← iteratedDeriv_succ']
    rw [heq]
    exact hf_cd1.continuous_deriv (by norm_num)
  have hcont_sum : Continuous (fun y => f y + iteratedDeriv 2 f y) :=
    (hfdiff.continuous).add hf_d2_cont
  have hsign : (∀ y, 0 < f y + iteratedDeriv 2 f y) ∨ (∀ y, f y + iteratedDeriv 2 f y < 0) := by
    rcases lt_or_gt_of_ne (hnone 0) with h0 | h0
    · right
      intro y
      by_contra hy
      push Not at hy
      obtain ⟨z, hz⟩ := intermediate_value_univ 0 y hcont_sum ⟨h0.le, hy⟩
      exact hnone z hz
    · left
      intro y
      by_contra hy
      push Not at hy
      obtain ⟨z, hz⟩ := intermediate_value_univ y 0 hcont_sum ⟨hy, h0.le⟩
      exact hnone z hz
  have hd_ne : deriv f 0 ≠ 0 := by
    have h0sq : (f 0) ^ 2 ≤ 1 := by
      have h1 := abs_le.mp (hfbd 0)
      nlinarith
    intro h0
    rw [h0] at hf0
    nlinarith
  have hderiv_neg_arg : ∀ (g : ℝ → ℝ) (hd : Differentiable ℝ g),
      deriv (fun x => g (-x)) = fun x => -deriv g (-x) := by
    intro g hd
    ext x
    have h1 : HasDerivAt (fun t => g (-t)) (deriv g (-x) * (-1)) x :=
      (hd _).hasDerivAt.comp x (hasDerivAt_neg x)
    rw [h1.deriv]
    ring
  have hiter2_neg_arg : ∀ (g : ℝ → ℝ) (hg : ContDiff ℝ 2 g) (y : ℝ),
      iteratedDeriv 2 (fun x => g (-x)) y = iteratedDeriv 2 g (-y) := by
    intro g hg y
    have hg1 : Differentiable ℝ g := hg.differentiable (by norm_num)
    have hg_cd1 : ContDiff ℝ 1 (deriv g) :=
      (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) g by norm_num; exact hg)).2.2
    have hg'1 : Differentiable ℝ (deriv g) := hg_cd1.differentiable (by norm_num)
    rw [iteratedDeriv_succ', iteratedDeriv_one, hderiv_neg_arg g hg1]
    have h1 : HasDerivAt (fun x => -deriv g (-x)) (-(deriv (deriv g) (-y) * (-1))) y :=
      ((hg'1 _).hasDerivAt.comp y (hasDerivAt_neg y)).neg
    rw [h1.deriv, ← iteratedDeriv_one, ← iteratedDeriv_succ']
    ring
  rcases hsign with hpos | hneg
  · rcases lt_or_gt_of_ne hd_ne with hd_neg | hd_pos
    · refine unit110_core (fun x => f (-x)) (hfdiff.comp contDiff_neg) (fun x => hfbd (-x)) ?_ ?_ ?_
      · rw [hderiv_neg_arg f (hfdiff.differentiable (by norm_num))]
        simpa using hf0
      · rw [hderiv_neg_arg f (hfdiff.differentiable (by norm_num))]
        simpa using hd_neg
      · intro y
        rw [hiter2_neg_arg f hfdiff y]
        exact hpos (-y)
    · exact unit110_core f hfdiff hfbd hf0 hd_pos hpos
  · rcases lt_or_gt_of_ne hd_ne with hd_neg | hd_pos
    · refine unit110_core (-f) hfdiff.neg (fun x => by simpa using hfbd x) ?_ ?_ ?_
      · rw [deriv.neg]
        simpa using hf0
      · rw [deriv.neg]
        linarith
      · intro y
        rw [iteratedDeriv_neg]
        dsimp
        linarith [hneg y]
    · refine unit110_core (-(fun x => f (-x))) (hfdiff.comp contDiff_neg).neg (fun x => by simpa using hfbd (-x)) ?_ ?_ ?_
      · rw [deriv.neg, hderiv_neg_arg f (hfdiff.differentiable (by norm_num))]
        simpa using hf0
      · rw [deriv.neg, hderiv_neg_arg f (hfdiff.differentiable (by norm_num))]
        simpa using hd_pos
      · intro y
        rw [iteratedDeriv_neg, hiter2_neg_arg f hfdiff y]
        dsimp
        linarith [hneg (-y)]

end Thsis.Unit110

