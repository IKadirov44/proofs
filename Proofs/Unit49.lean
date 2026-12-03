import Statements.PutnamBench.Putnam1967B1

open Nat Topology Filter Real
open PutnamBench

namespace Thsis.Unit49

private noncomputable def toC (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  x 0 + Complex.I * x 1

private lemma toC_add (x y : EuclideanSpace ℝ (Fin 2)) : toC (x + y) = toC x + toC y := by
  simp [toC]
  ring

private lemma toC_sub (x y : EuclideanSpace ℝ (Fin 2)) : toC (x - y) = toC x - toC y := by
  simp [toC]
  ring

private lemma toC_smul (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : toC (c • x) = (c : ℂ) * toC x := by
  simp [toC]
  ring

private lemma toC_norm (x : EuclideanSpace ℝ (Fin 2)) : ‖toC x‖ = ‖x‖ := by
  have h1 : ‖toC x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [toC]
    ring
  have h2 : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  nlinarith [norm_nonneg (toC x), norm_nonneg x]

private lemma toC_dist (x y : EuclideanSpace ℝ (Fin 2)) : dist (toC x) (toC y) = dist x y := by
  rw [Complex.dist_eq, dist_eq_norm, ← toC_sub, toC_norm]

private lemma toC_midpoint (x y : EuclideanSpace ℝ (Fin 2)) :
    toC (midpoint ℝ x y) = (toC x + toC y) / 2 := by
  rw [midpoint_eq_smul_add, toC_smul, toC_add]
  simp only [invOf_eq_inv, Complex.ofReal_inv, Complex.ofReal_ofNat]
  ring

private lemma chord_angle_cos_half {r : ℝ} (hr : 0 < r) {z w : ℂ}
    (hz : ‖z‖ = r) (hw : ‖w‖ = r) (hzw : ‖w - z‖ = r) :
    (w / z).re = 1 / 2 ∧ ((w / z).im = Real.sqrt 3 / 2 ∨ (w / z).im = -Real.sqrt 3 / 2) := by
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (hz ▸ hr.ne')
  set u := w / z
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_div, hw, hz, div_self hr.ne']
  have hu1_norm : ‖u - 1‖ = 1 := by
    have : u - 1 = (w - z) / z := by
      dsimp [u]
      field_simp
    rw [this, norm_div, hzw, hz, div_self hr.ne']
  have hsq1 : u.re ^ 2 + u.im ^ 2 = 1 := by
    have := congr_arg (· ^ 2) hu_norm
    rw [Complex.sq_norm, Complex.normSq_apply] at this
    simpa [sq] using this
  have hsq2 : (u.re - 1) ^ 2 + u.im ^ 2 = 1 := by
    have := congr_arg (· ^ 2) hu1_norm
    rw [Complex.sq_norm, Complex.normSq_apply] at this
    simpa [sq] using this
  have hre : u.re = 1 / 2 := by linarith
  have him_sq : u.im ^ 2 = 3 / 4 := by
    rw [hre] at hsq1
    linarith
  have him : u.im = Real.sqrt 3 / 2 ∨ u.im = -Real.sqrt 3 / 2 := by
    have h1 : u.im ^ 2 = (Real.sqrt 3 / 2) ^ 2 := by
      rw [him_sq, div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h1 with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  exact ⟨hre, him⟩

private lemma im_formula_aux (r : ℝ) (z : ZMod 6 → ℂ) (θ : ZMod 6 → ℝ)
    (hz_norm : ∀ i : ZMod 6, ‖z i‖ = r)
    (hz_eq_exp : ∀ i : ZMod 6, z i = z 0 * Complex.exp (Complex.I * θ i))
    (a b k : ZMod 6) :
    ((z k - z a) * star (z b - z a)).im =
      4 * r ^ 2 * Real.sin ((θ k - θ a) / 2) * Real.sin ((θ k - θ b) / 2) *
        Real.sin ((θ b - θ a) / 2) := by
  have hz_polar : ∀ i : ZMod 6, z i = z 0 * Complex.exp (Complex.I * θ i) := hz_eq_exp
  rw [hz_polar k, hz_polar a, hz_polar b]
  have hnorm0 : z 0 * star (z 0) = (r ^ 2 : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, ← Complex.sq_norm, hz_norm 0]
    norm_cast
  have hexp_conj : ∀ t : ℝ, star (Complex.exp (Complex.I * t)) = Complex.exp (-Complex.I * t) := by
    intro t
    rw [Complex.star_def, ← Complex.exp_conj]
    congr 1
    simp
  have hfact : (z 0 * Complex.exp (Complex.I * θ k) - z 0 * Complex.exp (Complex.I * θ a)) *
      star (z 0 * Complex.exp (Complex.I * θ b) - z 0 * Complex.exp (Complex.I * θ a)) =
      ((r ^ 2 : ℝ) : ℂ) * ((Complex.exp (Complex.I * θ k) - Complex.exp (Complex.I * θ a)) *
        (Complex.exp (-Complex.I * θ b) - Complex.exp (-Complex.I * θ a))) := by
    rw [star_sub, star_mul, star_mul, hexp_conj, hexp_conj]
    calc _ = (z 0 * star (z 0)) * ((Complex.exp (Complex.I * θ k) - Complex.exp (Complex.I * θ a)) *
          (Complex.exp (-Complex.I * θ b) - Complex.exp (-Complex.I * θ a))) := by ring
      _ = _ := by rw [hnorm0]; push_cast; ring
  rw [hfact, Complex.im_ofReal_mul]
  have h_ed : (Complex.exp (Complex.I * θ k) - Complex.exp (Complex.I * θ a)) *
      (Complex.exp (-Complex.I * θ b) - Complex.exp (-Complex.I * θ a)) =
      Complex.exp (Complex.I * ((θ k - θ b : ℝ) : ℂ)) -
      Complex.exp (Complex.I * ((θ k - θ a : ℝ) : ℂ)) -
      Complex.exp (Complex.I * ((θ a - θ b : ℝ) : ℂ)) + 1 := by
    have hm1 : Complex.exp (Complex.I * θ k) * Complex.exp (-Complex.I * θ b) =
        Complex.exp (Complex.I * ((θ k - θ b : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hm2 : Complex.exp (Complex.I * θ k) * Complex.exp (-Complex.I * θ a) =
        Complex.exp (Complex.I * ((θ k - θ a : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hm3 : Complex.exp (Complex.I * θ a) * Complex.exp (-Complex.I * θ b) =
        Complex.exp (Complex.I * ((θ a - θ b : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hm4 : Complex.exp (Complex.I * θ a) * Complex.exp (-Complex.I * θ a) = 1 := by
      rw [← Complex.exp_add, ← Complex.exp_zero]; congr 1; push_cast; ring
    linear_combination hm1 - hm2 - hm3 + hm4
  rw [h_ed]
  have him_exp : ∀ t : ℝ, (Complex.exp (Complex.I * t)).im = Real.sin t := by
    intro t
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_re, Complex.I_im, mul_zero, zero_add, add_zero, mul_one]
  simp only [Complex.add_im, Complex.sub_im, Complex.one_im, add_zero, him_exp]
  have htrig : Real.sin (θ k - θ b) - Real.sin (θ k - θ a) - Real.sin (θ a - θ b) =
      4 * Real.sin ((θ k - θ a) / 2) * Real.sin ((θ k - θ b) / 2) *
        Real.sin ((θ b - θ a) / 2) := by
    have hsin1 := Real.sin_sub_sin (θ k - θ b) (θ k - θ a)
    have hmid1 : ((θ k - θ b) - (θ k - θ a)) / 2 = -((θ b - θ a) / 2) := by ring
    have hmid2 : ((θ k - θ b) + (θ k - θ a)) / 2 = θ k - (θ a + θ b) / 2 := by ring
    rw [hmid1, hmid2, Real.sin_neg] at hsin1
    have hsin2 : Real.sin (θ a - θ b) = -2 * Real.sin ((θ b - θ a) / 2) * Real.cos ((θ b - θ a) / 2) := by
      have : θ a - θ b = 2 * (-((θ b - θ a) / 2)) := by ring
      rw [this, Real.sin_two_mul, Real.sin_neg, Real.cos_neg]
      ring
    have hcos2 : Real.cos (θ k - (θ a + θ b) / 2) - Real.cos ((θ b - θ a) / 2) =
        -2 * Real.sin ((θ k - θ a) / 2) * Real.sin ((θ k - θ b) / 2) := by
      have hcs := Real.cos_sub_cos (θ k - (θ a + θ b) / 2) ((θ b - θ a) / 2)
      have ha1 : (θ k - (θ a + θ b) / 2 + (θ b - θ a) / 2) / 2 = (θ k - θ a) / 2 := by ring
      have ha2 : (θ k - (θ a + θ b) / 2 - (θ b - θ a) / 2) / 2 = (θ k - θ b) / 2 := by ring
      rw [ha1, ha2] at hcs
      linarith only [hcs]
    rw [hsin1, hsin2]
    calc 2 * -Real.sin ((θ b - θ a) / 2) * Real.cos (θ k - (θ a + θ b) / 2) -
          -2 * Real.sin ((θ b - θ a) / 2) * Real.cos ((θ b - θ a) / 2)
        = -2 * Real.sin ((θ b - θ a) / 2) *
            (Real.cos (θ k - (θ a + θ b) / 2) - Real.cos ((θ b - θ a) / 2)) := by ring
      _ = -2 * Real.sin ((θ b - θ a) / 2) *
            (-2 * Real.sin ((θ k - θ a) / 2) * Real.sin ((θ k - θ b) / 2)) := by rw [hcos2]
      _ = 4 * Real.sin ((θ k - θ a) / 2) * Real.sin ((θ k - θ b) / 2) *
            Real.sin ((θ b - θ a) / 2) := by ring
  rw [htrig]
  ring

/-- Unit 49: PutnamBench.putnam_1967_b1 (Putnam 1967 B1). Prove exactly this statement; do not change it. -/
theorem proof (r : ℝ)
(L : ZMod 6 → (EuclideanSpace ℝ (Fin 2)))
(P Q R: EuclideanSpace ℝ (Fin 2))
(hP : P = midpoint ℝ (L 1) (L 2))
(hQ : Q = midpoint ℝ (L 3) (L 4))
(hR : R = midpoint ℝ (L 5) (L 0))
(hr : r > 0)
(hcyclic : ∃ (O : EuclideanSpace ℝ (Fin 2)), ∀ i : ZMod 6, dist O (L i) = r)
(horder : ∀ i j : ZMod 6, i ≠ j → i + 1 = j ∨ i = j + 1 ∨ segment ℝ (L i) (L j) ∩ interior (convexHull ℝ {L k | k : ZMod 6}) ≠ ∅)
(hlens : dist (L 0) (L 1) = r ∧ dist (L 2) (L 3) = r ∧ dist (L 4) (L 5) = r)
(hdist : L 1 ≠ L 2 ∧ L 3 ≠ L 4 ∧ L 5 ≠ L 0)
: dist P Q = dist R P ∧ dist Q R = dist P Q := by
  rcases hcyclic with ⟨O, hO⟩
  let z : ZMod 6 → ℂ := fun i => toC (L i - O)
  have hz_norm : ∀ i : ZMod 6, ‖z i‖ = r := by
    intro i
    dsimp [z]
    rw [toC_norm, ← dist_eq_norm, _root_.dist_comm]
    exact hO i
  have hz_inj : Function.Injective z := by
    intro i j hij
    by_contra hne
    have hLij : L i = L j := by
      have hsub : L i - O = L j - O := by
        have h1 : toC (L i - O - (L j - O)) = 0 := by
          rw [toC_sub]
          exact sub_eq_zero.mpr hij
        have h2 : ‖L i - O - (L j - O)‖ = 0 := by
          rw [← toC_norm, h1, norm_zero]
        exact sub_eq_zero.mp (norm_eq_zero.mp h2)
      exact sub_left_inj.mp hsub
    have hadj : ¬(i + 1 = j ∨ i = j + 1) := by
      rintro (h | h)
      · subst h
        fin_cases i
        · have hL : L 0 = L 1 := hLij; have := hlens.1; rw [hL, _root_.dist_self] at this; linarith
        · exact hdist.1 hLij
        · have hL : L 2 = L 3 := hLij; have := hlens.2.1; rw [hL, _root_.dist_self] at this; linarith
        · exact hdist.2.1 hLij
        · have hL : L 4 = L 5 := hLij; have := hlens.2.2; rw [hL, _root_.dist_self] at this; linarith
        · exact hdist.2.2 hLij
      · subst h
        fin_cases j
        · have hL : L 0 = L 1 := hLij.symm; have := hlens.1; rw [hL, _root_.dist_self] at this; linarith
        · exact hdist.1 hLij.symm
        · have hL : L 2 = L 3 := hLij.symm; have := hlens.2.1; rw [hL, _root_.dist_self] at this; linarith
        · exact hdist.2.1 hLij.symm
        · have hL : L 4 = L 5 := hLij.symm; have := hlens.2.2; rw [hL, _root_.dist_self] at this; linarith
        · exact hdist.2.2 hLij.symm
    have hseg := horder i j hne
    rcases hseg with h | h | hne_int
    · exact hadj (Or.inl h)
    · exact hadj (Or.inr h)
    · rw [hLij, segment_same] at hne_int
      have hLj_mem : L j ∈ interior (convexHull ℝ {L k | k : ZMod 6}) := by
        rcases Set.nonempty_iff_ne_empty.mpr hne_int with ⟨x, hx1, hx2⟩
        rw [Set.mem_singleton_iff] at hx1
        rwa [← hx1]
      have hconv_sub : convexHull ℝ {L k | k : ZMod 6} ⊆ Metric.closedBall O r := by
        refine convexHull_min ?_ (convex_closedBall O r)
        rintro _ ⟨k, rfl⟩
        rw [Metric.mem_closedBall, _root_.dist_comm]
        exact (hO k).le
      have hLj_ball : L j ∈ Metric.ball O r := by
        rw [← interior_closedBall O hr.ne']
        exact interior_mono hconv_sub hLj_mem
      rw [Metric.mem_ball, _root_.dist_comm, hO j] at hLj_ball
      linarith
  have hnonadj_sep : ∀ a b : ZMod 6, a ≠ b → a + 1 ≠ b → b + 1 ≠ a →
      ∃ k₁ k₂ : ZMod 6, 0 < ((z k₁ - z a) * star (z b - z a)).im ∧
        ((z k₂ - z a) * star (z b - z a)).im < 0 := by
    intro a b hab h1 h2
    have hne_int : segment ℝ (L a) (L b) ∩ interior (convexHull ℝ {L k | k : ZMod 6}) ≠ ∅ := by
      rcases horder a b hab with h | h | h
      · exact absurd h h1
      · exact absurd h.symm h2
      · exact h
    rcases Set.nonempty_iff_ne_empty.mpr hne_int with ⟨x, hx_seg, hx_int⟩
    let ℓ : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun y => ((toC (y - O) - z a) * star (z b - z a)).im
    have hℓ_aff : ∀ (s t : ℝ) (u v : EuclideanSpace ℝ (Fin 2)), s + t = 1 →
        ℓ (s • u + t • v) = s * ℓ u + t * ℓ v := by
      intro s t u v hst
      dsimp [ℓ]
      have hsub : s • u + t • v - O = s • (u - O) + t • (v - O) := by
        calc s • u + t • v - O = s • u + t • v - (s + t) • O := by rw [hst, one_smul]
          _ = s • (u - O) + t • (v - O) := by rw [add_smul, smul_sub, smul_sub]; abel
      rw [hsub, toC_add, toC_smul, toC_smul]
      have hz_sub : (s : ℂ) * toC (u - O) + (t : ℂ) * toC (v - O) - z a =
          (s : ℂ) * (toC (u - O) - z a) + (t : ℂ) * (toC (v - O) - z a) := by
        have hst_c : (s : ℂ) + (t : ℂ) = 1 := by exact_mod_cast hst
        calc (s : ℂ) * toC (u - O) + (t : ℂ) * toC (v - O) - z a
            = (s : ℂ) * toC (u - O) + (t : ℂ) * toC (v - O) - ((s : ℂ) + (t : ℂ)) * z a := by
              rw [hst_c, one_mul]
          _ = _ := by ring
      rw [hz_sub, add_mul, mul_assoc, mul_assoc, Complex.add_im, Complex.im_ofReal_mul,
        Complex.im_ofReal_mul]
    have hℓ_x : ℓ x = 0 := by
      rw [segment_eq_image] at hx_seg
      rcases hx_seg with ⟨t, _, rfl⟩
      rw [hℓ_aff (1 - t) t (L a) (L b) (by ring)]
      have hLa : ℓ (L a) = 0 := by
        dsimp [ℓ, z]
        simp
      have hLb : ℓ (L b) = 0 := by
        dsimp [ℓ, z]
        have : (toC (L b - O) - toC (L a - O)) *
            (starRingEnd ℂ) (toC (L b - O) - toC (L a - O)) =
            (Complex.normSq (toC (L b - O) - toC (L a - O)) : ℂ) :=
          Complex.mul_conj _
        rw [this, Complex.ofReal_im]
      rw [hLa, hLb]
      ring
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hx_int
    rcases hx_int with ⟨δ, hδ_pos, hδ_ball⟩
    have hd_ne : z b - z a ≠ 0 := sub_ne_zero.mpr (fun h => hab (hz_inj h).symm)
    let v_c : ℂ := (δ / (2 * ‖z b - z a‖)) * (Complex.I * (z b - z a))
    let v : EuclideanSpace ℝ (Fin 2) := ![v_c.re, v_c.im] |> WithLp.toLp 2
    have hv_toC : toC v = v_c := by
      dsimp [toC, v]
      apply Complex.ext <;> simp
    have hv_norm : ‖v‖ = δ / 2 := by
      rw [← toC_norm, hv_toC]
      dsimp [v_c]
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, norm_div, Complex.norm_real,
        Real.norm_of_nonneg hδ_pos.le, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg _)]
      field_simp [norm_ne_zero_iff.mpr hd_ne]
    have hx_plus : x + v ∈ convexHull ℝ {L k | k : ZMod 6} := by
      refine hδ_ball ?_
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, hv_norm]
      linarith
    have hx_minus : x - v ∈ convexHull ℝ {L k | k : ZMod 6} := by
      refine hδ_ball ?_
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, hv_norm]
      linarith
    have hℓ_pos : 0 < ℓ (x + v) := by
      have h1 : ℓ (x + v) = ℓ x + ((toC v) * star (z b - z a)).im := by
        dsimp [ℓ]
        rw [show x + v - O = (x - O) + v by abel, toC_add, add_sub_right_comm, add_mul,
          Complex.add_im]
      rw [h1, hℓ_x, zero_add, hv_toC]
      dsimp [v_c]
      have : (δ / (2 * ‖z b - z a‖) : ℂ) * (Complex.I * (z b - z a)) * star (z b - z a) =
          ((δ / (2 * ‖z b - z a‖) * Complex.normSq (z b - z a) : ℝ) : ℂ) * Complex.I := by
        rw [mul_assoc, mul_assoc, Complex.star_def, Complex.mul_conj]
        push_cast
        ring
      rw [← Complex.star_def, this, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      have hnsq : 0 < Complex.normSq (z b - z a) := Complex.normSq_pos.mpr hd_ne
      have hnd : 0 < ‖z b - z a‖ := norm_pos_iff.mpr hd_ne
      nlinarith [div_pos hδ_pos (by positivity : 0 < 2 * ‖z b - z a‖)]
    have hℓ_neg : ℓ (x - v) < 0 := by
      have h1 : ℓ (x - v) = ℓ x - ((toC v) * star (z b - z a)).im := by
        dsimp [ℓ]
        rw [show x - v - O = (x - O) - v by abel, toC_sub, sub_right_comm, sub_mul, Complex.sub_im]
      rw [h1, hℓ_x, zero_sub]
      linarith [hℓ_pos, show ℓ (x + v) = ((toC v) * star (z b - z a)).im by
        dsimp [ℓ]
        rw [show x + v - O = (x - O) + v by abel, toC_add, add_sub_right_comm, add_mul,
          Complex.add_im]
        change ℓ x + (toC v * star (z b - z a)).im = (toC v * star (z b - z a)).im
        rw [hℓ_x, zero_add]]
    have hex_pos : ∃ k₁ : ZMod 6, 0 < ℓ (L k₁) := by
      by_contra hno
      push Not at hno
      have hsub : convexHull ℝ {L k | k : ZMod 6} ⊆ {y | ℓ y ≤ 0} := by
        refine convexHull_min ?_ ?_
        · rintro _ ⟨k, rfl⟩
          exact hno k
        · intro u hu v hv s t hs ht hst
          rw [Set.mem_setOf_eq, hℓ_aff s t u v hst]
          change ℓ u ≤ 0 at hu; change ℓ v ≤ 0 at hv
          exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hs hu) (mul_nonpos_of_nonneg_of_nonpos ht hv)
      have hxp : ℓ (x + v) ≤ 0 := hsub hx_plus
      linarith only [hxp, hℓ_pos]
    have hex_neg : ∃ k₂ : ZMod 6, ℓ (L k₂) < 0 := by
      by_contra hno
      push Not at hno
      have hsub : convexHull ℝ {L k | k : ZMod 6} ⊆ {y | 0 ≤ ℓ y} := by
        refine convexHull_min ?_ ?_
        · rintro _ ⟨k, rfl⟩
          exact hno k
        · intro u hu v hv s t hs ht hst
          rw [Set.mem_setOf_eq, hℓ_aff s t u v hst]
          change 0 ≤ ℓ u at hu; change 0 ≤ ℓ v at hv
          exact add_nonneg (mul_nonneg hs hu) (mul_nonneg ht hv)
      have hxm : 0 ≤ ℓ (x - v) := hsub hx_minus
      linarith only [hxm, hℓ_neg]
    rcases hex_pos with ⟨k₁, hk₁⟩
    rcases hex_neg with ⟨k₂, hk₂⟩
    exact ⟨k₁, k₂, hk₁, hk₂⟩
  -- Define angles θ i ∈ [0, 2π) relative to z 0
  let θ : ZMod 6 → ℝ := fun i =>
    let a := Complex.arg (z i / z 0)
    if 0 ≤ a then a else a + 2 * π
  have hθ_range : ∀ i, 0 ≤ θ i ∧ θ i < 2 * π := by
    intro i
    dsimp [θ]
    have h1 := Complex.neg_pi_lt_arg (z i / z 0)
    have h2 := Complex.arg_le_pi (z i / z 0)
    split_ifs with h
    · exact ⟨h, by linarith [Real.pi_pos]⟩
    · exact ⟨by linarith, by linarith⟩
  have hθ0 : θ 0 = 0 := by
    dsimp [θ]
    have hz0 : z 0 ≠ 0 := norm_ne_zero_iff.mp (hz_norm 0 ▸ hr.ne')
    rw [div_self hz0, Complex.arg_one]
    simp
  have hz_eq_exp : ∀ i : ZMod 6, z i = z 0 * Complex.exp (Complex.I * θ i) := by
    intro i
    have hz0 : z 0 ≠ 0 := norm_ne_zero_iff.mp (hz_norm 0 ▸ hr.ne')
    have hnorm : ‖z i / z 0‖ = 1 := by
      rw [norm_div, hz_norm i, hz_norm 0, div_self hr.ne']
    have hexp := Complex.norm_mul_exp_arg_mul_I (z i / z 0)
    rw [hnorm] at hexp
    simp only [Complex.ofReal_one, one_mul] at hexp
    rw [mul_comm] at hexp
    have hθ_exp : Complex.exp (Complex.I * θ i) = Complex.exp (Complex.I * Complex.arg (z i / z 0)) := by
      dsimp [θ]
      split_ifs
      · rfl
      · push_cast
        rw [mul_add, Complex.exp_add, mul_comm Complex.I (2 * ↑π), Complex.exp_two_pi_mul_I, mul_one]
    rw [hθ_exp, hexp, mul_div_cancel₀ _ hz0]
  have hθ_inj : Function.Injective θ := by
    intro i j hij
    apply hz_inj
    rw [hz_eq_exp i, hz_eq_exp j, hij]
  -- Sort ZMod 6 by θ into Fin 6
  let θ_set : Finset ℝ := Finset.univ.image θ
  have hθ_card : θ_set.card = 6 := by
    rw [Finset.card_image_of_injective _ hθ_inj, Finset.card_univ, ZMod.card]
  let e_ord : Fin 6 ≃o θ_set := θ_set.orderIsoOfFin hθ_card
  let σ_inv : Fin 6 → ZMod 6 := fun k =>
    Classical.choose (Finset.mem_image.mp (e_ord k).2)
  have hθ_σ : ∀ k : Fin 6, θ (σ_inv k) = (e_ord k).1 := fun k =>
    (Classical.choose_spec (Finset.mem_image.mp (e_ord k).2)).2
  have hσ_inj : Function.Injective σ_inv := by
    intro a b hab
    have h1 : (e_ord a).1 = (e_ord b).1 := by rw [← hθ_σ a, ← hθ_σ b, hab]
    exact e_ord.injective (Subtype.ext h1)
  have hσ_mono : StrictMono (fun k : Fin 6 => θ (σ_inv k)) := by
    intro a b hab
    dsimp only
    rw [hθ_σ a, hθ_σ b]
    exact e_ord.strictMono hab
  have hσ_0 : σ_inv 0 = 0 := by
    have h0_mem : (0 : ℝ) ∈ θ_set :=
      Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, hθ0⟩
    obtain ⟨k, hk⟩ := e_ord.surjective ⟨0, h0_mem⟩
    have hk0 : k = 0 := by
      by_contra hkne
      have hlt : θ (σ_inv 0) < θ (σ_inv k) := hσ_mono (Fin.pos_of_ne_zero hkne)
      rw [hθ_σ k, hk] at hlt
      linarith [(hθ_range (σ_inv 0)).1]
    subst hk0
    have hθ_eq : θ (σ_inv 0) = θ 0 := by
      rw [hθ_σ 0, hk, hθ0]
    exact hθ_inj hθ_eq
  -- Compute sign of ((z k - z a) * star (z b - z a)).im
  have him_formula := im_formula_aux r z θ hz_norm hz_eq_exp
  -- Adjacent elements in Fin 6 order must be adjacent in ZMod 6
  have hadj_ZMod : ∀ p q : Fin 6, (p + 1 = q) →
      σ_inv p + 1 = σ_inv q ∨ σ_inv p = σ_inv q + 1 := by
    intro p q hpq
    by_contra hnot
    have hne : σ_inv p ≠ σ_inv q := fun h => by
      have := hσ_inj h
      omega
    have h1 : σ_inv p + 1 ≠ σ_inv q := fun h => hnot (Or.inl h)
    have h2 : σ_inv q + 1 ≠ σ_inv p := fun h => hnot (Or.inr h.symm)
    rcases hnonadj_sep (σ_inv p) (σ_inv q) hne h1 h2 with ⟨k₁, k₂, hk₁, hk₂⟩
    rw [him_formula] at hk₁ hk₂
    have hσ_surj : Function.Surjective σ_inv :=
      (Fintype.bijective_iff_injective_and_card σ_inv).mpr ⟨hσ_inj, by simp⟩ |>.2
    have hsign_all : ∀ k : ZMod 6,
        0 ≤ 4 * r ^ 2 * Real.sin ((θ k - θ (σ_inv p)) / 2) *
          Real.sin ((θ k - θ (σ_inv q)) / 2) *
          Real.sin ((θ (σ_inv q) - θ (σ_inv p)) / 2) := by
      intro k
      rcases hσ_surj k with ⟨j, rfl⟩
      by_cases hp5 : p = 5
      · subst hp5
        have hq0 : q = 0 := by omega
        subst hq0
        have h0j : θ (σ_inv 0) ≤ θ (σ_inv j) := hσ_mono.monotone (Fin.zero_le j)
        have hj5 : θ (σ_inv j) ≤ θ (σ_inv 5) := hσ_mono.monotone (Fin.le_last j)
        have hs1 : 0 ≤ Real.sin ((θ (σ_inv j) - θ (σ_inv 0)) / 2) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [(hθ_range (σ_inv j)).2, (hθ_range (σ_inv 0)).1])
        have hs2 : Real.sin ((θ (σ_inv j) - θ (σ_inv 5)) / 2) ≤ 0 := by
          rw [← neg_nonneg, ← Real.sin_neg]
          exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [(hθ_range (σ_inv 5)).2, (hθ_range (σ_inv j)).1])
        have hs3 : Real.sin ((θ (σ_inv 0) - θ (σ_inv 5)) / 2) ≤ 0 := by
          rw [← neg_nonneg, ← Real.sin_neg]
          exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [(hθ_range (σ_inv 5)).2, (hθ_range (σ_inv 0)).1])
        have hmul : 0 ≤ Real.sin ((θ (σ_inv j) - θ (σ_inv 0)) / 2) *
            (Real.sin ((θ (σ_inv j) - θ (σ_inv 5)) / 2) *
            Real.sin ((θ (σ_inv 0) - θ (σ_inv 5)) / 2)) :=
          mul_nonneg hs1 (mul_nonneg_of_nonpos_of_nonpos hs2 hs3)
        have hprod : 0 ≤ 4 * r ^ 2 * (Real.sin ((θ (σ_inv j) - θ (σ_inv 0)) / 2) *
            (Real.sin ((θ (σ_inv j) - θ (σ_inv 5)) / 2) *
            Real.sin ((θ (σ_inv 0) - θ (σ_inv 5)) / 2))) :=
          mul_nonneg (by positivity) hmul
        linarith only [hprod]
      · have hp_lt : p < q := by
          have : p.val + 1 = q.val := by
            have := congr_arg Fin.val hpq
            simp only [Fin.val_add, Fin.val_one] at this
            rw [Nat.mod_eq_of_lt (by omega)] at this
            exact this
          exact Fin.mk_lt_mk.mpr (by omega)
        have hba : 0 < θ (σ_inv q) - θ (σ_inv p) := sub_pos.mpr (hσ_mono hp_lt)
        have hs3 : 0 ≤ Real.sin ((θ (σ_inv q) - θ (σ_inv p)) / 2) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [(hθ_range (σ_inv q)).2, (hθ_range (σ_inv p)).1])
        have hj_cases : j ≤ p ∨ q ≤ j := by omega
        have hs12 : 0 ≤ Real.sin ((θ (σ_inv j) - θ (σ_inv p)) / 2) *
            Real.sin ((θ (σ_inv j) - θ (σ_inv q)) / 2) := by
          rcases hj_cases with hjp | hqj
          · have hle1 : θ (σ_inv j) ≤ θ (σ_inv p) := hσ_mono.monotone hjp
            have hle2 : θ (σ_inv j) ≤ θ (σ_inv q) := hle1.trans (hσ_mono hp_lt).le
            have hs1 : Real.sin ((θ (σ_inv j) - θ (σ_inv p)) / 2) ≤ 0 := by
              rw [← neg_nonneg, ← Real.sin_neg]
              exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [(hθ_range (σ_inv p)).2, (hθ_range (σ_inv j)).1])
            have hs2 : Real.sin ((θ (σ_inv j) - θ (σ_inv q)) / 2) ≤ 0 := by
              rw [← neg_nonneg, ← Real.sin_neg]
              exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [(hθ_range (σ_inv q)).2, (hθ_range (σ_inv j)).1])
            exact mul_nonneg_of_nonpos_of_nonpos hs1 hs2
          · have hge2 : θ (σ_inv q) ≤ θ (σ_inv j) := hσ_mono.monotone hqj
            have hge1 : θ (σ_inv p) ≤ θ (σ_inv j) := (hσ_mono hp_lt).le.trans hge2
            have hs1 : 0 ≤ Real.sin ((θ (σ_inv j) - θ (σ_inv p)) / 2) :=
              Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [(hθ_range (σ_inv j)).2, (hθ_range (σ_inv p)).1])
            have hs2 : 0 ≤ Real.sin ((θ (σ_inv j) - θ (σ_inv q)) / 2) :=
              Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [(hθ_range (σ_inv j)).2, (hθ_range (σ_inv q)).1])
            exact mul_nonneg hs1 hs2
        have hprod : 0 ≤ 4 * r ^ 2 * (Real.sin ((θ (σ_inv j) - θ (σ_inv p)) / 2) *
            Real.sin ((θ (σ_inv j) - θ (σ_inv q)) / 2) *
            Real.sin ((θ (σ_inv q) - θ (σ_inv p)) / 2)) :=
          mul_nonneg (by positivity) (mul_nonneg hs12 hs3)
        linarith only [hprod]
    linarith only [hsign_all k₂, hk₂]
  -- Deduce σ_inv k = k or σ_inv k = -k for all k
  have hσ_cases : (∀ k : Fin 6, σ_inv k = (k.val : ZMod 6)) ∨
      (∀ k : Fin 6, σ_inv k = -(k.val : ZMod 6)) := by
    have h01 := hadj_ZMod 0 1 (by decide)
    rw [hσ_0] at h01
    rcases h01 with h1 | h1
    · left
      have h1' : σ_inv 1 = 1 := by
        have : (0 : ZMod 6) + 1 = σ_inv 1 := h1
        simpa using this.symm
      have h2' : σ_inv 2 = 2 := by
        rcases hadj_ZMod 1 2 (by decide) with h | h
        · rw [h1'] at h; exact h.symm.trans (by decide)
        · exfalso; rw [h1'] at h
          have : σ_inv 2 = 0 := by linear_combination -h
          exact absurd (hσ_inj (this.trans hσ_0.symm)) (by decide)
      have h3' : σ_inv 3 = 3 := by
        rcases hadj_ZMod 2 3 (by decide) with h | h
        · rw [h2'] at h; exact h.symm.trans (by decide)
        · exfalso; rw [h2'] at h
          have : σ_inv 3 = 1 := by linear_combination -h
          exact absurd (hσ_inj (this.trans h1'.symm)) (by decide)
      have h4' : σ_inv 4 = 4 := by
        rcases hadj_ZMod 3 4 (by decide) with h | h
        · rw [h3'] at h; exact h.symm.trans (by decide)
        · exfalso; rw [h3'] at h
          have : σ_inv 4 = 2 := by linear_combination -h
          exact absurd (hσ_inj (this.trans h2'.symm)) (by decide)
      have h5' : σ_inv 5 = 5 := by
        rcases hadj_ZMod 4 5 (by decide) with h | h
        · rw [h4'] at h; exact h.symm.trans (by decide)
        · exfalso; rw [h4'] at h
          have : σ_inv 5 = 3 := by linear_combination -h
          exact absurd (hσ_inj (this.trans h3'.symm)) (by decide)
      intro k
      fin_cases k <;> simp [hσ_0, h1', h2', h3', h4', h5']
    · right
      have h1' : σ_inv 1 = 5 := by
        have : (0 : ZMod 6) = σ_inv 1 + 1 := h1
        exact (eq_sub_of_add_eq this.symm).trans (by decide)
      have h2' : σ_inv 2 = 4 := by
        rcases hadj_ZMod 1 2 (by decide) with h | h
        · exfalso; rw [h1'] at h
          have : σ_inv 2 = 0 := by rw [← h]; decide
          exact absurd (hσ_inj (this.trans hσ_0.symm)) (by decide)
        · rw [h1'] at h
          linear_combination -h
      have h3' : σ_inv 3 = 3 := by
        rcases hadj_ZMod 2 3 (by decide) with h | h
        · exfalso; rw [h2'] at h
          have : σ_inv 3 = 5 := by rw [← h]; decide
          exact absurd (hσ_inj (this.trans h1'.symm)) (by decide)
        · rw [h2'] at h
          linear_combination -h
      have h4' : σ_inv 4 = 2 := by
        rcases hadj_ZMod 3 4 (by decide) with h | h
        · exfalso; rw [h3'] at h
          have : σ_inv 4 = 4 := by rw [← h]; decide
          exact absurd (hσ_inj (this.trans h2'.symm)) (by decide)
        · rw [h3'] at h
          linear_combination -h
      have h5' : σ_inv 5 = 1 := by
        rcases hadj_ZMod 4 5 (by decide) with h | h
        · exfalso; rw [h4'] at h
          have : σ_inv 5 = 3 := by rw [← h]; decide
          exact absurd (hσ_inj (this.trans h3'.symm)) (by decide)
        · rw [h4'] at h
          linear_combination -h
      intro k
      fin_cases k <;> simp [hσ_0, h1', h2', h3', h4', h5'] <;> decide
  -- Now deduce z_{2k+1} = ω * z_{2k} with ω^2 - ω + 1 = 0 and ‖ω‖ = 1
  have hchord_rel : ∃ ω : ℂ, ω ^ 2 - ω + 1 = 0 ∧ ‖ω‖ = 1 ∧
      z 1 = ω * z 0 ∧ z 3 = ω * z 2 ∧ z 5 = ω * z 4 := by
    have hcos_eq : ∀ i j : ZMod 6, ‖z j - z i‖ = r →
        z j / z i = 1 / 2 + Complex.I * (Real.sqrt 3 / 2) ∨
        z j / z i = 1 / 2 - Complex.I * (Real.sqrt 3 / 2) := by
      intro i j hij
      rcases chord_angle_cos_half hr (hz_norm i) (hz_norm j) hij with ⟨hre, him | him⟩
      · left; apply Complex.ext <;> simp [hre, him]
      · right; apply Complex.ext <;> simp [hre, him]; ring
    have h01_d : ‖z 1 - z 0‖ = r := by
      dsimp [z]; rw [← toC_sub, toC_norm, ← dist_eq_norm, dist_sub_right, _root_.dist_comm]; exact hlens.1
    have h23_d : ‖z 3 - z 2‖ = r := by
      dsimp [z]; rw [← toC_sub, toC_norm, ← dist_eq_norm, dist_sub_right, _root_.dist_comm]; exact hlens.2.1
    have h45_d : ‖z 5 - z 4‖ = r := by
      dsimp [z]; rw [← toC_sub, toC_norm, ← dist_eq_norm, dist_sub_right, _root_.dist_comm]; exact hlens.2.2
    let ω₁ : ℂ := 1 / 2 + Complex.I * (Real.sqrt 3 / 2)
    let ω₂ : ℂ := 1 / 2 - Complex.I * (Real.sqrt 3 / 2)
    have hω₁_sq : ω₁ ^ 2 - ω₁ + 1 = 0 := by
      dsimp [ω₁]
      apply Complex.ext <;> simp [sq] <;> ring_nf <;>
        try (rw [Real.sq_sqrt (by norm_num)]; norm_num)
    have hω₂_sq : ω₂ ^ 2 - ω₂ + 1 = 0 := by
      dsimp [ω₂]
      apply Complex.ext <;> simp [sq] <;> ring_nf <;>
        try (rw [Real.sq_sqrt (by norm_num)]; norm_num)
    have hω₁_norm : ‖ω₁‖ = 1 := by
      have hsq : ‖ω₁‖ ^ 2 = 1 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        dsimp [ω₁]; simp; ring_nf; rw [Real.sq_sqrt (by norm_num)]; norm_num
      exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg ω₁])
    have hω₂_norm : ‖ω₂‖ = 1 := by
      have hsq : ‖ω₂‖ ^ 2 = 1 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        dsimp [ω₂]; simp; ring_nf; rw [Real.sq_sqrt (by norm_num)]; norm_num
      exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg ω₂])
    have hdiv_exp : ∀ i j : ZMod 6, z j / z i = Complex.exp (Complex.I * ((θ j - θ i : ℝ) : ℂ)) := by
      intro i j
      have hz0 : z 0 ≠ 0 := norm_ne_zero_iff.mp (hz_norm 0 ▸ hr.ne')
      have hexp_sub : Complex.I * (θ j : ℂ) - Complex.I * (θ i : ℂ) =
          Complex.I * ((θ j - θ i : ℝ) : ℂ) := by
        push_cast; ring
      rw [hz_eq_exp j, hz_eq_exp i, mul_div_mul_left _ _ hz0, ← Complex.exp_sub, hexp_sub]
    have him_sin : ∀ i j : ZMod 6, (z j / z i).im = Real.sin (θ j - θ i) := by
      intro i j
      rw [hdiv_exp i j, mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_re, Complex.I_im, mul_zero, zero_add, add_zero, mul_one]
    have him_pos : ∀ i j : ZMod 6, 0 < θ j - θ i → θ j - θ i < π →
        ‖z j - z i‖ = r → z j = ω₁ * z i := by
      intro i j hpos hlt hij
      have hzi0 : z i ≠ 0 := norm_ne_zero_iff.mp (hz_norm i ▸ hr.ne')
      rcases hcos_eq i j hij with h | h
      · exact (div_eq_iff hzi0).mp h
      · exfalso
        have him_eq : (z j / z i).im = -Real.sqrt 3 / 2 := by
          rw [h]
          simp only [Complex.sub_im, Complex.div_ofNat_im, Complex.one_im, Complex.mul_im,
            Complex.I_re, Complex.I_im, Complex.div_ofNat_re, Complex.ofReal_re, Complex.ofReal_im,
            mul_zero, zero_add, one_mul, zero_div]
          ring
        have hs_eq := him_sin i j
        rw [him_eq] at hs_eq
        have hs_pos : 0 < Real.sin (θ j - θ i) := Real.sin_pos_of_pos_of_lt_pi hpos hlt
        have hsqrt_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
        linarith only [hs_eq, hs_pos, hsqrt_pos]
    have him_neg : ∀ i j : ZMod 6, 0 < θ j - θ i → π < θ j - θ i → θ j - θ i < 2 * π →
        ‖z j - z i‖ = r → z j = ω₂ * z i := by
      intro i j hpos hgt hlt hij
      have hzi0 : z i ≠ 0 := norm_ne_zero_iff.mp (hz_norm i ▸ hr.ne')
      rcases hcos_eq i j hij with h | h
      · exfalso
        have him_eq : (z j / z i).im = Real.sqrt 3 / 2 := by
          rw [h]
          simp only [Complex.add_im, Complex.div_ofNat_im, Complex.one_im, Complex.mul_im,
            Complex.I_re, Complex.I_im, Complex.div_ofNat_re, Complex.ofReal_re, Complex.ofReal_im,
            mul_zero, zero_add, one_mul, zero_div]
        have hs_eq := him_sin i j
        rw [him_eq] at hs_eq
        have hs_neg : Real.sin (θ j - θ i) < 0 := by
          rw [← neg_pos, ← Real.sin_sub_pi]
          exact Real.sin_pos_of_pos_of_lt_pi (by linarith only [hgt]) (by linarith only [hlt])
        have hsqrt_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
        linarith only [hs_eq, hs_neg, hsqrt_pos]
      · exact (div_eq_iff hzi0).mp h
    have hre_cos_eq : ∀ i j : ZMod 6, (z j / z i).re = Real.cos (θ j - θ i) := by
      intro i j
      rw [hdiv_exp i j, mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero]; ring
    have hre_cos : ∀ i j : ZMod 6, ‖z j - z i‖ = r → Real.cos (θ j - θ i) = 1 / 2 := by
      intro i j hij
      rw [← hre_cos_eq i j]
      exact (chord_angle_cos_half hr (hz_norm i) (hz_norm j) hij).1
    have hangle_pair : ∀ t : ℝ, 0 < t → t < 2 * π → Real.cos t = 1 / 2 →
        t = π / 3 ∨ t = 5 * π / 3 := by
      intro t ht0 ht2 hcos
      by_cases hlt : t ≤ π
      · left
        have h1 : Real.cos t = Real.cos (π / 3) := by rw [hcos, Real.cos_pi_div_three]
        exact Real.injOn_cos ⟨ht0.le, hlt⟩ ⟨by positivity, by linarith [Real.pi_pos]⟩ h1
      · right
        have hlt' : π < t := not_le.mp hlt
        have h1 : Real.cos (2 * π - t) = Real.cos (π / 3) := by
          rw [Real.cos_two_pi_sub, hcos, Real.cos_pi_div_three]
        have h2 := Real.injOn_cos ⟨by linarith, by linarith⟩ ⟨by positivity, by linarith [Real.pi_pos]⟩ h1
        linarith
    rcases hσ_cases with hinc | hdec
    · have h01 : θ 0 < θ 1 := by simpa [hinc 0, hinc 1] using hσ_mono (by decide : (0 : Fin 6) < 1)
      have h12 : θ 1 < θ 2 := by simpa [hinc 1, hinc 2] using hσ_mono (by decide : (1 : Fin 6) < 2)
      have h23 : θ 2 < θ 3 := by simpa [hinc 2, hinc 3] using hσ_mono (by decide : (2 : Fin 6) < 3)
      have h34 : θ 3 < θ 4 := by simpa [hinc 3, hinc 4] using hσ_mono (by decide : (3 : Fin 6) < 4)
      have h45 : θ 4 < θ 5 := by simpa [hinc 4, hinc 5] using hσ_mono (by decide : (4 : Fin 6) < 5)
      have ha1 := hangle_pair (θ 1 - θ 0) (by linarith) (by linarith [(hθ_range 1).2, (hθ_range 0).1]) (hre_cos 0 1 h01_d)
      have ha2 := hangle_pair (θ 3 - θ 2) (by linarith) (by linarith [(hθ_range 3).2, (hθ_range 2).1]) (hre_cos 2 3 h23_d)
      have ha3 := hangle_pair (θ 5 - θ 4) (by linarith) (by linarith [(hθ_range 5).2, (hθ_range 4).1]) (hre_cos 4 5 h45_d)
      have hsum : (θ 1 - θ 0) + (θ 3 - θ 2) + (θ 5 - θ 4) < 2 * π := by
        linarith [(hθ_range 5).2, (hθ_range 0).1]
      rcases ha1 with ha1 | ha1 <;> rcases ha2 with ha2 | ha2 <;> rcases ha3 with ha3 | ha3
      · refine ⟨ω₁, hω₁_sq, hω₁_norm,
          him_pos 0 1 (by linarith) (by linarith [Real.pi_pos]) h01_d,
          him_pos 2 3 (by linarith) (by linarith [Real.pi_pos]) h23_d,
          him_pos 4 5 (by linarith) (by linarith [Real.pi_pos]) h45_d⟩
      all_goals (exfalso; linarith [Real.pi_pos])
    · have hd1 : σ_inv 1 = 5 := (hdec 1).trans (by decide)
      have hd2 : σ_inv 2 = 4 := (hdec 2).trans (by decide)
      have hd3 : σ_inv 3 = 3 := (hdec 3).trans (by decide)
      have hd4 : σ_inv 4 = 2 := (hdec 4).trans (by decide)
      have hd5 : σ_inv 5 = 1 := (hdec 5).trans (by decide)
      have h05 : θ 0 < θ 5 := by
        have h := hσ_mono (by decide : (0 : Fin 6) < 1); dsimp only at h; rwa [hσ_0, hd1] at h
      have h54 : θ 5 < θ 4 := by
        have h := hσ_mono (by decide : (1 : Fin 6) < 2); dsimp only at h; rwa [hd1, hd2] at h
      have h43 : θ 4 < θ 3 := by
        have h := hσ_mono (by decide : (2 : Fin 6) < 3); dsimp only at h; rwa [hd2, hd3] at h
      have h32 : θ 3 < θ 2 := by
        have h := hσ_mono (by decide : (3 : Fin 6) < 4); dsimp only at h; rwa [hd3, hd4] at h
      have h21 : θ 2 < θ 1 := by
        have h := hσ_mono (by decide : (4 : Fin 6) < 5); dsimp only at h; rwa [hd4, hd5] at h
      have ha1 := hangle_pair (θ 1 - θ 0) (by linarith) (by linarith [(hθ_range 1).2, (hθ_range 0).1]) (hre_cos 0 1 h01_d)
      have h23_d' : ‖z 2 - z 3‖ = r := by rw [← norm_neg, neg_sub]; exact h23_d
      have h45_d' : ‖z 4 - z 5‖ = r := by rw [← norm_neg, neg_sub]; exact h45_d
      have ha2 := hangle_pair (θ 2 - θ 3) (by linarith) (by linarith [(hθ_range 2).2, (hθ_range 3).1]) (hre_cos 3 2 h23_d')
      have ha3 := hangle_pair (θ 4 - θ 5) (by linarith) (by linarith [(hθ_range 4).2, (hθ_range 5).1]) (hre_cos 5 4 h45_d')
      have hsum : (2 * π - (θ 1 - θ 0)) + (θ 2 - θ 3) + (θ 4 - θ 5) < 2 * π := by
        linarith [hθ0, h05, h32, h21, h54, h43]
      have hω_prod : ω₁ * ω₂ = 1 := by
        dsimp [ω₁, ω₂]
        have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        apply Complex.ext <;> simp <;> ring_nf <;> try (rw [hsq]; norm_num)
      rcases ha1 with ha1 | ha1 <;> rcases ha2 with ha2 | ha2 <;> rcases ha3 with ha3 | ha3
      · exfalso; linarith [Real.pi_pos]
      · exfalso; linarith [Real.pi_pos]
      · exfalso; linarith [Real.pi_pos]
      · exfalso; linarith [Real.pi_pos]
      · refine ⟨ω₂, hω₂_sq, hω₂_norm, ?_, ?_, ?_⟩
        · exact him_neg 0 1 (by linarith) (by linarith [Real.pi_pos]) (by linarith [(hθ_range 1).2, (hθ_range 0).1]) h01_d
        · have hz23 := him_pos 3 2 (by linarith) (by linarith [Real.pi_pos]) h23_d'
          calc z 3 = 1 * z 3 := (one_mul _).symm
            _ = (ω₂ * ω₁) * z 3 := by rw [mul_comm ω₂ ω₁, hω_prod]
            _ = ω₂ * (ω₁ * z 3) := by ring
            _ = ω₂ * z 2 := by rw [← hz23]
        · have hz45 := him_pos 5 4 (by linarith) (by linarith [Real.pi_pos]) h45_d'
          calc z 5 = 1 * z 5 := (one_mul _).symm
            _ = (ω₂ * ω₁) * z 5 := by rw [mul_comm ω₂ ω₁, hω_prod]
            _ = ω₂ * (ω₁ * z 5) := by ring
            _ = ω₂ * z 4 := by rw [← hz45]
      · exfalso; linarith [Real.pi_pos]
      · exfalso; linarith [Real.pi_pos]
      · exfalso; linarith [Real.pi_pos]
  rcases hchord_rel with ⟨ω, hω_sq, hω_norm, hz1, hz3, hz5⟩
  let pC := toC (P - O)
  let qC := toC (Q - O)
  let rC := toC (R - O)
  have hpC : pC = (z 1 + z 2) / 2 := by
    dsimp [pC, z]
    rw [hP, toC_sub, toC_midpoint, toC_sub, toC_sub]; ring
  have hqC : qC = (z 3 + z 4) / 2 := by
    dsimp [qC, z]
    rw [hQ, toC_sub, toC_midpoint, toC_sub, toC_sub]; ring
  have hrC : rC = (z 5 + z 0) / 2 := by
    dsimp [rC, z]
    rw [hR, toC_sub, toC_midpoint, toC_sub, toC_sub]; ring
  have hPR : pC - rC = -ω * (qC - pC) := by
    rw [hpC, hqC, hrC, hz1, hz3, hz5]
    linear_combination ((z 2 - z 0) / 2) * hω_sq
  have hQR : qC - rC = -ω ^ 2 * (qC - pC) := by
    have h1 : qC - rC = (qC - pC) + (pC - rC) := by ring
    rw [h1, hPR]
    have hω2 : ω ^ 2 - ω + 1 = 0 := hω_sq
    linear_combination (qC - pC) * hω2
  have hdPQ : dist P Q = ‖qC - pC‖ := by
    rw [dist_eq_norm, norm_sub_rev, ← toC_norm (Q - P)]
    dsimp [pC, qC]
    rw [← toC_sub, sub_sub_sub_cancel_right]
  have hdRP : dist R P = ‖pC - rC‖ := by
    rw [dist_eq_norm, norm_sub_rev, ← toC_norm (P - R)]
    dsimp [pC, rC]
    rw [← toC_sub, sub_sub_sub_cancel_right]
  have hdQR : dist Q R = ‖qC - rC‖ := by
    rw [dist_eq_norm, ← toC_norm (Q - R)]
    dsimp [qC, rC]
    rw [← toC_sub, sub_sub_sub_cancel_right]
  rw [hdPQ, hdRP, hdQR, hPR, hQR, norm_mul, norm_mul, norm_neg, norm_neg, norm_pow, hω_norm,
    one_pow, one_mul]
  exact ⟨rfl, rfl⟩

end Thsis.Unit49
