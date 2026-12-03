import Statements.PutnamBench.Putnam1967B6

open Nat Topology Filter
open PutnamBench

namespace Thsis.Unit54

private lemma helper (f : ℝ → ℝ → ℝ)
    (fdiff : (∀ y : ℝ, Differentiable ℝ (fun x : ℝ => f x y)) ∧
      (∀ x : ℝ, Differentiable ℝ (fun y : ℝ => f x y)))
    (fcont : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1})
    (fbound : ∀ x y : ℝ, (x ^ 2 + y ^ 2 ≤ 1) → |f x y| ≤ 1)
    (hf0 : f 0 0 < 1) :
    ∃ x0 y0 : ℝ, (x0 ^ 2 + y0 ^ 2 < 1) ∧
      ((deriv (fun x : ℝ => f x y0) x0) ^ 2 + (deriv (fun y : ℝ => f x0 y) y0) ^ 2 ≤ 16) := by
  let D : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1}
  have hD_sub : D ⊆ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1 := by
    intro p hp
    simp only [D, Set.mem_setOf_eq] at hp
    refine ⟨abs_le.mp ?_, abs_le.mp ?_⟩
    · rw [← sq_le_one_iff_abs_le_one]; nlinarith [sq_nonneg p.2]
    · rw [← sq_le_one_iff_abs_le_one]; nlinarith [sq_nonneg p.1]
  have hD_closed : IsClosed D :=
    isClosed_le (by fun_prop) continuous_const
  have hD_cpt : IsCompact D :=
    (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hD_closed hD_sub
  have hD_ne : D.Nonempty := ⟨(0, 0), by simp [D]⟩
  let g : ℝ × ℝ → ℝ := fun p => f p.1 p.2 + 2 * (p.1 ^ 2 + p.2 ^ 2)
  have hg_cont : ContinuousOn g D :=
    fcont.add (Continuous.continuousOn (by fun_prop))
  obtain ⟨⟨x0, y0⟩, hp0_mem, hp0_min⟩ := hD_cpt.exists_isMinOn hD_ne hg_cont
  have h_lt : x0 ^ 2 + y0 ^ 2 < 1 := by
    by_contra hge
    have hp0_eq : x0 ^ 2 + y0 ^ 2 = 1 := le_antisymm hp0_mem (not_lt.mp hge)
    have h_bd : -1 ≤ f x0 y0 := (abs_le.mp (fbound x0 y0 hp0_mem)).1
    have h_g0 : g (x0, y0) ≤ g (0, 0) := hp0_min (by simp [D])
    dsimp [g] at h_g0
    linarith
  have hU_open_x : IsOpen {x : ℝ | x ^ 2 + y0 ^ 2 < 1} :=
    isOpen_lt (by fun_prop) continuous_const
  have hx0_mem : x0 ∈ {x : ℝ | x ^ 2 + y0 ^ 2 < 1} := h_lt
  have hmin_x : IsLocalMin (fun x => g (x, y0)) x0 := by
    refine Filter.eventually_of_mem (hU_open_x.mem_nhds hx0_mem) fun x hx => ?_
    exact hp0_min (le_of_lt (show x ^ 2 + y0 ^ 2 < 1 from hx))
  have hU_open_y : IsOpen {y : ℝ | x0 ^ 2 + y ^ 2 < 1} :=
    isOpen_lt (by fun_prop) continuous_const
  have hy0_mem : y0 ∈ {y : ℝ | x0 ^ 2 + y ^ 2 < 1} := h_lt
  have hmin_y : IsLocalMin (fun y => g (x0, y)) y0 := by
    refine Filter.eventually_of_mem (hU_open_y.mem_nhds hy0_mem) fun y hy => ?_
    exact hp0_min (le_of_lt (show x0 ^ 2 + y ^ 2 < 1 from hy))
  have hdx_g : deriv (fun x => g (x, y0)) x0 = 0 := hmin_x.deriv_eq_zero
  have hdy_g : deriv (fun y => g (x0, y)) y0 = 0 := hmin_y.deriv_eq_zero
  have hdx : deriv (fun x => f x y0) x0 = -4 * x0 := by
    have h1 : HasDerivAt (fun x => f x y0) (deriv (fun x => f x y0) x0) x0 :=
      (fdiff.1 y0 x0).hasDerivAt
    have h2 : HasDerivAt (fun x => 2 * (x ^ 2 + y0 ^ 2)) (4 * x0) x0 := by
      simpa [show (2 : ℝ) * (2 * x0) = 4 * x0 by ring] using
        ((hasDerivAt_pow 2 x0).add_const (y0 ^ 2)).const_mul 2
    have h_eq := (h1.add h2).deriv
    change deriv (fun x => f x y0 + 2 * (x ^ 2 + y0 ^ 2)) x0 = _ at h_eq
    dsimp [g] at hdx_g
    linarith
  have hdy : deriv (fun y => f x0 y) y0 = -4 * y0 := by
    have h1 : HasDerivAt (fun y => f x0 y) (deriv (fun y => f x0 y) y0) y0 :=
      (fdiff.2 x0 y0).hasDerivAt
    have h2 : HasDerivAt (fun y => 2 * (x0 ^ 2 + y ^ 2)) (4 * y0) y0 := by
      simpa [show (2 : ℝ) * (2 * y0) = 4 * y0 by ring] using
        ((hasDerivAt_pow 2 y0).const_add (x0 ^ 2)).const_mul 2
    have h_eq := (h1.add h2).deriv
    change deriv (fun y => f x0 y + 2 * (x0 ^ 2 + y ^ 2)) y0 = _ at h_eq
    dsimp [g] at hdy_g
    linarith
  refine ⟨x0, y0, h_lt, ?_⟩
  rw [hdx, hdy]
  nlinarith

/-- Unit 54: PutnamBench.putnam_1967_b6 (Putnam 1967 B6). Prove exactly this statement; do not change it. -/
theorem proof (f : ℝ → ℝ → ℝ)
(fdiff : (∀ y : ℝ, Differentiable ℝ (fun x : ℝ => f x y)) ∧ (∀ x : ℝ, Differentiable ℝ (fun y : ℝ => f x y)))
(fcont : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1})
(fbound : ∀ x y : ℝ, (x ^ 2 + y ^ 2 ≤ 1) → |f x y| ≤ 1)
: ∃ x0 y0 : ℝ, (x0 ^ 2 + y0 ^ 2 < 1) ∧ ((deriv (fun x : ℝ => f x y0) x0) ^ 2 + (deriv (fun y : ℝ => f x0 y) y0) ^ 2 ≤ 16) := by
  by_cases hf0 : f 0 0 < 1
  · exact helper f fdiff fcont fbound hf0
  · have h_neg0 : -f 0 0 < 1 := by
      have h0 : |f 0 0| ≤ 1 := fbound 0 0 (by norm_num)
      linarith [le_abs_self (f 0 0), neg_le_abs (f 0 0), not_lt.mp hf0]
    have h_neg_diff : (∀ y : ℝ, Differentiable ℝ (fun x : ℝ => -f x y)) ∧
        (∀ x : ℝ, Differentiable ℝ (fun y : ℝ => -f x y)) :=
      ⟨fun y => (fdiff.1 y).neg, fun x => (fdiff.2 x).neg⟩
    have h_neg_cont : ContinuousOn (fun p : ℝ × ℝ => -f p.1 p.2) {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1} :=
      fcont.neg
    have h_neg_bound : ∀ x y : ℝ, (x ^ 2 + y ^ 2 ≤ 1) → |-f x y| ≤ 1 := by
      intro x y hxy
      rw [abs_neg]
      exact fbound x y hxy
    obtain ⟨x0, y0, hlt, hle⟩ := helper (fun x y => -f x y) h_neg_diff h_neg_cont h_neg_bound h_neg0
    refine ⟨x0, y0, hlt, ?_⟩
    simpa [deriv.neg'] using hle

end Thsis.Unit54
