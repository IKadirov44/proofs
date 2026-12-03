import Statements.PutnamBench.Putnam1970B6

open Metric Set EuclideanGeometry Filter Topology
open PutnamBench

namespace Thsis.Unit78

private noncomputable def toC (x : EuclideanSpace ℝ (Fin 2)) : ℂ := ⟨x 0, x 1⟩

private lemma toC_add (x y : EuclideanSpace ℝ (Fin 2)) : toC (x + y) = toC x + toC y := by
  apply Complex.ext <;> simp [toC]

private lemma toC_sub (x y : EuclideanSpace ℝ (Fin 2)) : toC (x - y) = toC x - toC y := by
  apply Complex.ext <;> simp [toC]

private lemma toC_smul (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : toC (c • x) = (c : ℂ) * toC x := by
  apply Complex.ext <;> simp [toC]

private lemma toC_norm (x : EuclideanSpace ℝ (Fin 2)) : ‖toC x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply,
    EuclideanSpace.norm_sq_eq]
  simp [toC, Fin.sum_univ_two, sq]

private lemma toC_dist (x y : EuclideanSpace ℝ (Fin 2)) : dist (toC x) (toC y) = dist x y := by
  rw [Complex.dist_eq, dist_eq_norm, ← toC_sub, toC_norm]

private lemma toC_re_mul_conj (x y : EuclideanSpace ℝ (Fin 2)) :
    (toC x * star (toC y)).re = inner ℝ x y := by
  simp [toC, Complex.mul_re, EuclideanSpace.inner_eq_star_dotProduct]
  ring

private lemma toC_im_mul_conj (x y : EuclideanSpace ℝ (Fin 2)) :
    (toC x * star (toC y)).im = x 1 * y 0 - x 0 * y 1 := by
  simp [toC, Complex.mul_im]
  ring

private lemma cospherical_of_cross_ratio_real {z0 z1 z2 z3 : ℂ}
    (hnoncol : ((z1 - z0) * star (z2 - z0)).im ≠ 0)
    (hcr : ((z1 - z3) * star (z2 - z3) * (z2 - z0) * star (z1 - z0)).im = 0) :
    Cospherical ({z0, z1, z2, z3} : Set ℂ) := by
  let w1 := z1 - z0
  let w2 := z2 - z0
  let w3 := z3 - z0
  let d : ℝ := 2 * (w1 * star w2).im
  have hd : d ≠ 0 := mul_ne_zero two_ne_zero hnoncol
  let c : ℂ := -Complex.I * (Complex.normSq w2 * w1 - Complex.normSq w1 * w2) / (d : ℂ)
  refine ⟨z0 + c, ‖c‖, ?_⟩
  have hne : (w1 * star w2).im ≠ 0 := hnoncol
  have hre : ∀ w : ℂ, 2 * (c * star w).re =
      -(Complex.normSq w1 * (w2 * star w).im - Complex.normSq w2 * (w1 * star w).im) / (w1 * star w2).im := by
    intro w
    have hc_eq : c * star w = -Complex.I *
        ((Complex.normSq w2 * (w1 * star w) - Complex.normSq w1 * (w2 * star w)) / (d : ℂ)) := by
      dsimp [c]
      ring
    have him : ((Complex.normSq w2 * (w1 * star w) - Complex.normSq w1 * (w2 * star w)) / (d : ℂ)).im =
        (Complex.normSq w2 * (w1 * star w).im - Complex.normSq w1 * (w2 * star w).im) / d := by
      rw [Complex.div_ofReal_im, Complex.sub_im]
      simp [Complex.mul_im]
    rw [hc_eq, Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, him]
    dsimp [d]
    field_simp [hne]
    ring
  have hdist_sq : ∀ w : ℂ, 2 * (c * star w).re = Complex.normSq w → dist (z0 + w) (z0 + c) = ‖c‖ := by
    intro w hw
    rw [Complex.dist_eq, show z0 + w - (z0 + c) = w - c by ring]
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
      Complex.normSq_sub, ← Complex.star_def]
    have : (w * star c).re = (c * star w).re := by
      simp [Complex.mul_re]; ring
    linarith
  have hw1 : dist z1 (z0 + c) = ‖c‖ := by
    rw [show z1 = z0 + w1 by dsimp [w1]; ring]
    apply hdist_sq w1
    rw [hre w1]
    have hww : (w1 * star w1).im = 0 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_im]
    have h21 : (w2 * star w1).im = -(w1 * star w2).im := by
      simp [Complex.mul_im]; ring
    rw [hww, h21]
    simp only [mul_zero, sub_zero, mul_neg, neg_neg]
    exact mul_div_cancel_right₀ _ hne
  have hw2 : dist z2 (z0 + c) = ‖c‖ := by
    rw [show z2 = z0 + w2 by dsimp [w2]; ring]
    apply hdist_sq w2
    rw [hre w2]
    have hww : (w2 * star w2).im = 0 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_im]
    rw [hww]
    simp only [mul_zero, zero_sub, neg_neg]
    exact mul_div_cancel_right₀ _ hne
  have hw3 : dist z3 (z0 + c) = ‖c‖ := by
    rw [show z3 = z0 + w3 by dsimp [w3]; ring]
    apply hdist_sq w3
    rw [hre w3]
    have hnum : Complex.normSq w1 * (w2 * star w3).im - Complex.normSq w2 * (w1 * star w3).im =
        -(Complex.normSq w3 * (w1 * star w2).im) := by
      have hcr' : ((w1 - w3) * star (w2 - w3) * w2 * star w1).im = 0 := by
        simpa [w1, w2, w3] using hcr
      have hexp : ((w1 - w3) * star (w2 - w3) * w2 * star w1).im =
          -(Complex.normSq w1 * (w2 * star w3).im - Complex.normSq w2 * (w1 * star w3).im +
            Complex.normSq w3 * (w1 * star w2).im) := by
        simp [Complex.mul_im, Complex.mul_re, Complex.normSq_apply]
        ring
      linarith
    rw [hnum, neg_neg]
    exact mul_div_cancel_right₀ _ hne
  rintro p (rfl | rfl | rfl | rfl)
  · simp
  · exact hw1
  · exact hw2
  · exact hw3

private lemma tangent_line_perp {O L0 L1 I : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (hr : 0 < r) (hne : L0 ≠ L1) (hcol : Collinear ℝ ({I, L0, L1} : Set (EuclideanSpace ℝ (Fin 2))))
    (hdist : dist O I = r)
    (huniq : ∀ J, Collinear ℝ ({J, L0, L1} : Set (EuclideanSpace ℝ (Fin 2))) → dist O J = r → J = I) :
    inner ℝ (I - O) (L1 - L0) = 0 := by
  have hv : L1 - L0 ≠ 0 := sub_ne_zero.mpr hne.symm
  have hv2 : (‖L1 - L0‖ ^ 2 : ℝ) ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
  obtain ⟨p₀, v₀, hp₀⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).mp hcol
  obtain ⟨sI, hsI⟩ := hp₀ I (by simp)
  obtain ⟨s0, hs0⟩ := hp₀ L0 (by simp)
  obtain ⟨s1, hs1⟩ := hp₀ L1 (by simp)
  have hvs : L1 - L0 = (s1 - s0) • v₀ := by
    rw [hs1, hs0, vadd_eq_add, vadd_eq_add]
    simp only [sub_smul, add_sub_add_right_eq_sub]
  have hs10 : s1 - s0 ≠ 0 := by
    intro h0
    apply hv
    rw [hvs, h0, zero_smul]
  let t : ℝ := -(2 * inner ℝ (I - O) (L1 - L0)) / ‖L1 - L0‖ ^ 2
  let J : EuclideanSpace ℝ (Fin 2) := I + t • (L1 - L0)
  have hJcol : Collinear ℝ ({J, L0, L1} : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨p₀, v₀, ?_⟩
    rintro x (rfl | rfl | rfl)
    · refine ⟨sI + t * (s1 - s0), ?_⟩
      dsimp [J]
      rw [hsI, hvs, vadd_eq_add, add_smul, mul_smul]
      abel
    · exact ⟨s0, hs0⟩
    · exact ⟨s1, hs1⟩
  have hJdist : dist O J = r := by
    rw [_root_.dist_comm, dist_eq_norm]
    rw [← sq_eq_sq₀ (norm_nonneg _) hr.le]
    have hIO : ‖I - O‖ ^ 2 = r ^ 2 := by
      rw [← dist_eq_norm, _root_.dist_comm, hdist]
    have hJO : J - O = (I - O) + t • (L1 - L0) := by dsimp [J]; abel
    rw [hJO, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hIO,
      real_inner_smul_right]
    dsimp [t]
    field_simp [hv2]
    ring
  have hJI : J = I := huniq J hJcol hJdist
  have htv : t • (L1 - L0) = 0 := by
    have : I + t • (L1 - L0) = I + 0 := by simpa [J] using hJI
    exact add_left_cancel this
  rcases smul_eq_zero.mp htv with ht0 | hv0
  · dsimp [t] at ht0
    have h2 : -(2 * inner ℝ (I - O) (L1 - L0)) = 0 := (div_eq_zero_iff.mp ht0).resolve_right hv2
    linarith
  · exact absurd hv0 hv

private lemma volume_triangle (O p q : EuclideanSpace ℝ (Fin 2)) :
    (MeasureTheory.volume (convexHull ℝ ({O, p, q} : Set (EuclideanSpace ℝ (Fin 2))))).toReal =
      |(toC (p - O) * star (toC (q - O))).im| / 2 := by
  let e : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] ℝ × ℝ :=
    { toFun := fun x => (x 0, x 1)
      invFun := fun y => !₂[y.1, y.2]
      left_inv := fun x => by ext i; fin_cases i <;> rfl
      right_inv := fun y => by ext <;> rfl
      map_add' := fun x y => by ext <;> rfl
      map_smul' := fun c x => by ext <;> rfl }
  have he_mp : MeasureTheory.MeasurePreserving e MeasureTheory.volume MeasureTheory.volume := by
    have h1 := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)
    have h2 := MeasureTheory.volume_preserving_finTwoArrow ℝ
    exact h2.comp h1
  have htrans : MeasureTheory.volume (convexHull ℝ ({O, p, q} : Set (EuclideanSpace ℝ (Fin 2)))) =
      MeasureTheory.volume (convexHull ℝ ({0, p - O, q - O} : Set (EuclideanSpace ℝ (Fin 2)))) := by
    have himg : convexHull ℝ ({O, p, q} : Set (EuclideanSpace ℝ (Fin 2))) =
        (fun x => x + O) '' convexHull ℝ ({0, p - O, q - O} : Set (EuclideanSpace ℝ (Fin 2))) := by
      let T : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) :=
        AffineMap.id ℝ (EuclideanSpace ℝ (Fin 2)) + AffineMap.const ℝ _ O
      have haff : (fun x : EuclideanSpace ℝ (Fin 2) => x + O) = ⇑T := rfl
      rw [haff, AffineMap.image_convexHull]
      congr 1
      ext x
      simp [T, sub_add_cancel, eq_comm]
    rw [himg]
    have hpre : (fun x : EuclideanSpace ℝ (Fin 2) => x + O) ''
        convexHull ℝ ({0, p - O, q - O} : Set (EuclideanSpace ℝ (Fin 2))) =
        (fun x => x + (-O)) ⁻¹' convexHull ℝ ({0, p - O, q - O} : Set (EuclideanSpace ℝ (Fin 2))) := by
      ext x; simp [← sub_eq_add_neg]
    rw [hpre, MeasureTheory.measure_preimage_add_right]
  rw [htrans]
  let T0 : Set (ℝ × ℝ) := {x | 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ x.1 + x.2 ≤ 1}
  have hT0_meas : MeasurableSet T0 := by
    refine (measurableSet_le measurable_const measurable_fst).inter
      ((measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_le (measurable_fst.add measurable_snd) measurable_const))
  have hT0_vol : MeasureTheory.volume T0 = 1 / 2 := by
    let g : (ℝ × ℝ) → (ℝ × ℝ) := fun x => (1 - x.1, 1 - x.2)
    have hg_vol : MeasureTheory.volume (g '' T0) = MeasureTheory.volume T0 := by
      have himg_g : g '' T0 = (fun x : ℝ × ℝ => x + (-((1 : ℝ), (1 : ℝ)))) ⁻¹'
          ((-LinearMap.id : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) '' T0) := by
        ext x; constructor
        · rintro ⟨y, hy, rfl⟩
          refine ⟨y, hy, ?_⟩
          ext <;> simp [g, sub_eq_add_neg]
        · rintro ⟨y, hy, hyx⟩
          refine ⟨y, hy, ?_⟩
          have hx1 := congr_arg Prod.fst hyx
          have hx2 := congr_arg Prod.snd hyx
          simp at hx1 hx2
          ext <;> dsimp [g] <;> linarith
      rw [himg_g, MeasureTheory.measure_preimage_add_right, MeasureTheory.Measure.addHaar_image_linearMap]
      have hdet_neg : (-LinearMap.id : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)).det = 1 := by
        rw [show (-LinearMap.id : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) = (-1 : ℝ) • LinearMap.id by ext <;> simp,
          LinearMap.det_smul, LinearMap.det_id, Module.finrank_prod, Module.finrank_self]
        norm_num
      rw [hdet_neg]
      simp
    have hunion : T0 ∪ g '' T0 = Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
      ext x; constructor
      · rintro (hx | ⟨y, hy, rfl⟩)
        · exact ⟨⟨hx.1, by linarith [hx.2.1, hx.2.2]⟩, ⟨hx.2.1, by linarith [hx.1, hx.2.2]⟩⟩
        · exact ⟨⟨by linarith [hy.1, hy.2.1, hy.2.2], by linarith [hy.1]⟩,
            ⟨by linarith [hy.1, hy.2.1, hy.2.2], by linarith [hy.2.1]⟩⟩
      · rintro ⟨⟨hx1, hx1'⟩, ⟨hx2, hx2'⟩⟩
        by_cases hsum : x.1 + x.2 ≤ 1
        · exact Or.inl ⟨hx1, hx2, hsum⟩
        · right
          refine ⟨(1 - x.1, 1 - x.2), ⟨by linarith, by linarith, by linarith⟩, by ext <;> simp [g]⟩
    have hinter : MeasureTheory.volume (T0 ∩ g '' T0) = 0 := by
      let A : AffineSubspace ℝ (ℝ × ℝ) := AffineSubspace.mk' (1, 0) (Submodule.span ℝ {(-1, 1)})
      have hsub : T0 ∩ g '' T0 ⊆ (A : Set (ℝ × ℝ)) := by
        rintro ⟨x1, x2⟩ ⟨hx, ⟨y1, y2⟩, hy, heq⟩
        have hsum1 : x1 + x2 ≤ 1 := hx.2.2
        have hsum2 : y1 + y2 ≤ 1 := hy.2.2
        have hx1 : 1 - y1 = x1 := congr_arg Prod.fst heq
        have hx2 : 1 - y2 = x2 := congr_arg Prod.snd heq
        have hsum : x1 + x2 = 1 := by linarith
        change (x1, x2) -ᵥ (1, 0) ∈ Submodule.span ℝ {((-1 : ℝ), (1 : ℝ))}
        rw [vsub_eq_sub, show (x1, x2) - (1, 0) = x2 • ((-1 : ℝ), (1 : ℝ)) by
          ext <;> simp; linarith]
        exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
      have hne_top : A ≠ ⊤ := by
        intro htop
        have hmem : ((0 : ℝ), (0 : ℝ)) ∈ (A : Set (ℝ × ℝ)) := by
          rw [htop]; trivial
        dsimp [A] at hmem
        rw [SetLike.mem_coe, AffineSubspace.mem_mk', Submodule.mem_span_singleton] at hmem
        rcases hmem with ⟨c, hc⟩
        have hc1 : c * (-1) = 0 - 1 := congr_arg Prod.fst hc
        have hc2 : c * 1 = 0 - 0 := congr_arg Prod.snd hc
        linarith
      exact MeasureTheory.measure_mono_null hsub
        (MeasureTheory.Measure.addHaar_affineSubspace MeasureTheory.volume A hne_top)
    have hIcc : MeasureTheory.volume (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) = 1 := by
      rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod, Real.volume_Icc]
      norm_num
    have hsum_vol := MeasureTheory.measure_union_add_inter (μ := MeasureTheory.volume) T0 (t := g '' T0) (by
      have hpre : g '' T0 = (fun x : ℝ × ℝ => (1 - x.1, 1 - x.2)) ⁻¹' T0 := by
        ext x; constructor
        · rintro ⟨y, hy, rfl⟩; simpa [g] using hy
        · intro hx; refine ⟨(1 - x.1, 1 - x.2), hx, by ext <;> simp [g]⟩
      rw [hpre]
      exact hT0_meas.preimage (Measurable.prodMk (measurable_const.sub measurable_fst)
        (measurable_const.sub measurable_snd)))
    rw [hunion, hIcc, hinter, add_zero, hg_vol] at hsum_vol
    have h2 : (2 : ENNReal) * MeasureTheory.volume T0 = 1 := by
      rw [two_mul]; exact hsum_vol.symm
    have hne0 : (2 : ENNReal) ≠ 0 := by norm_num
    have hne_top : (2 : ENNReal) ≠ ⊤ := by norm_num
    rw [← ENNReal.mul_right_inj hne0 hne_top, h2, one_div, ENNReal.mul_inv_cancel hne0 hne_top]
  let u := p - O
  let v := q - O
  let f : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := fun x => (x.1 * u 0 + x.2 * v 0, x.1 * u 1 + x.2 * v 1)
      map_add' := fun x y => by ext <;> simp <;> ring
      map_smul' := fun c x => by ext <;> simp <;> ring }
  have himg_eq : convexHull ℝ ({0, p - O, q - O} : Set (EuclideanSpace ℝ (Fin 2))) =
      e ⁻¹' (f '' T0) := by
    have he_conv : e '' convexHull ℝ ({0, p - O, q - O} : Set (EuclideanSpace ℝ (Fin 2))) = f '' T0 := by
      rw [show (e '' convexHull ℝ ({0, p - O, q - O} : Set (EuclideanSpace ℝ (Fin 2)))) =
        e.toLinearMap '' convexHull ℝ ({0, p - O, q - O} : Set (EuclideanSpace ℝ (Fin 2))) from rfl,
        LinearMap.image_convexHull]
      have hs : e.toLinearMap '' ({0, p - O, q - O} : Set (EuclideanSpace ℝ (Fin 2))) =
          {(0, 0), (u 0, u 1), (v 0, v 1)} := by
        ext x; constructor
        · rintro ⟨y, (rfl | rfl | rfl), rfl⟩
          · simp [e]
          · right; left; rfl
          · right; right; rfl
        · rintro (rfl | rfl | rfl)
          · exact ⟨0, Or.inl rfl, by ext <;> simp [e]⟩
          · exact ⟨u, Or.inr (Or.inl rfl), rfl⟩
          · exact ⟨v, Or.inr (Or.inr rfl), rfl⟩
      rw [hs]
      ext ⟨x1, x2⟩; constructor
      · intro hx
        have hconv_f : Convex ℝ (f '' T0) := by
          refine Convex.linear_image ?_ f
          intro a ha b hb s t hs ht hst
          refine ⟨?_, ?_, ?_⟩
          · dsimp; nlinarith [ha.1, hb.1]
          · dsimp; nlinarith [ha.2.1, hb.2.1]
          · dsimp; nlinarith [ha.2.2, hb.2.2]
        have hsub : ({(0, 0), (u 0, u 1), (v 0, v 1)} : Set (ℝ × ℝ)) ⊆ f '' T0 := by
          rintro y (rfl | rfl | rfl)
          · exact ⟨(0, 0), ⟨le_rfl, le_rfl, by norm_num⟩, by ext <;> simp [f]⟩
          · exact ⟨(1, 0), ⟨by norm_num, le_rfl, by norm_num⟩, by ext <;> simp [f]⟩
          · exact ⟨(0, 1), ⟨le_rfl, by norm_num, by norm_num⟩, by ext <;> simp [f]⟩
        exact convexHull_min hsub hconv_f hx
      · rintro ⟨⟨a, b⟩, ⟨ha, hb, hab⟩, heq⟩
        rw [← heq]
        have h0 : ((0 : ℝ), (0 : ℝ)) ∈ convexHull ℝ ({(0, 0), (u 0, u 1), (v 0, v 1)} : Set (ℝ × ℝ)) :=
          subset_convexHull _ _ (Or.inl rfl)
        have h1 : (u 0, u 1) ∈ convexHull ℝ ({(0, 0), (u 0, u 1), (v 0, v 1)} : Set (ℝ × ℝ)) :=
          subset_convexHull _ _ (Or.inr (Or.inl rfl))
        have h2 : (v 0, v 1) ∈ convexHull ℝ ({(0, 0), (u 0, u 1), (v 0, v 1)} : Set (ℝ × ℝ)) :=
          subset_convexHull _ _ (Or.inr (Or.inr rfl))
        have hcomb : (1 - a - b) • ((0 : ℝ), (0 : ℝ)) + a • (u 0, u 1) + b • (v 0, v 1) ∈
            convexHull ℝ ({(0, 0), (u 0, u 1), (v 0, v 1)} : Set (ℝ × ℝ)) := by
          have h12 : (1 - a - b) • ((0 : ℝ), (0 : ℝ)) + (a + b) •
              ((if a + b = 0 then (u 0, u 1) else (a / (a + b)) • (u 0, u 1) + (b / (a + b)) • (v 0, v 1))) =
              (1 - a - b) • ((0 : ℝ), (0 : ℝ)) + a • (u 0, u 1) + b • (v 0, v 1) := by
            by_cases h0ab : a + b = 0
            · have ha0 : a = 0 := by linarith
              have hb0 : b = 0 := by linarith
              simp [ha0, hb0]
            · rw [if_neg h0ab, smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ h0ab,
                mul_div_cancel₀ _ h0ab, add_assoc]
          rw [← h12]
          refine convex_convexHull ℝ _ h0 ?_ (by linarith) (by linarith) (by linarith)
          by_cases h0ab : a + b = 0
          · simp [h0ab, h1]
          · rw [if_neg h0ab]
            exact (convex_convexHull ℝ _ h1 h2 (div_nonneg ha (by linarith)) (div_nonneg hb (by linarith))
              (by field_simp [h0ab]))
        convert hcomb using 1
        ext <;> simp [f]
    rw [← he_conv, e.injective.preimage_image]
  rw [himg_eq, he_mp.measure_preimage]
  · rw [MeasureTheory.Measure.addHaar_image_linearMap, hT0_vol]
    have hdet : f.det = -(toC (p - O) * star (toC (q - O))).im := by
      let eqv : (ℝ × ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) :=
        { toFun := fun x i => if i = 0 then x.1 else x.2
          invFun := fun y => (y 0, y 1)
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun y => by ext i; fin_cases i <;> rfl
          map_add' := fun ⟨_, _⟩ ⟨_, _⟩ => by ext i; fin_cases i <;> rfl
          map_smul' := fun c ⟨_, _⟩ => by ext i; fin_cases i <;> rfl }
      let b : Module.Basis (Fin 2) ℝ (ℝ × ℝ) := Module.Basis.ofEquivFun eqv
      have hmat : LinearMap.toMatrix b b f = !![u 0, v 0; u 1, v 1] := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [b, eqv, f, LinearMap.toMatrix_apply, Module.Basis.ofEquivFun]
      rw [← LinearMap.det_toMatrix b f, hmat, Matrix.det_fin_two]
      simp [toC, u, v, Complex.mul_im]
      ring
    rw [hdet, abs_neg, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]
    norm_num
    ring
  · have hT0_closed : IsClosed T0 :=
      (isClosed_le continuous_const continuous_fst).inter
        ((isClosed_le continuous_const continuous_snd).inter
        (isClosed_le (continuous_fst.add continuous_snd) continuous_const))
    have hT0_sub : T0 ⊆ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
      rintro ⟨x1, x2⟩ ⟨h1, h2, h12⟩
      exact ⟨⟨h1, by linarith⟩, ⟨h2, by linarith⟩⟩
    have hT0_comp : IsCompact T0 := (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hT0_closed hT0_sub
    exact ((hT0_comp.image f.continuous_of_finiteDimensional).measurableSet).nullMeasurableSet

private lemma mem_interior_convexHull_triangle {a b c : EuclideanSpace ℝ (Fin 2)}
    (hnoncol : (toC (b - a) * star (toC (c - a))).im ≠ 0)
    {c0 c1 c2 : ℝ} (hc0 : 0 < c0) (hc1 : 0 < c1) (hc2 : 0 < c2) (hsum : c0 + c1 + c2 = 1) :
    c0 • a + c1 • b + c2 • c ∈ interior (convexHull ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2)))) := by
  let u := b - a
  let v := c - a
  have hdet : u 1 * v 0 - u 0 * v 1 ≠ 0 := by
    rw [← toC_im_mul_conj u v]; exact hnoncol
  let Δ : ℝ := u 0 * v 1 - u 1 * v 0
  have hΔ : Δ ≠ 0 := by intro h; apply hdet; dsimp [Δ] at h; linarith
  let g : (ℝ × ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x => x.1 • u + x.2 • v
      invFun := fun y => ((v 1 * y 0 - v 0 * y 1) / Δ, (u 0 * y 1 - u 1 * y 0) / Δ)
      left_inv := fun ⟨x1, x2⟩ => by
        ext
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          field_simp [hΔ]
          dsimp [Δ]; ring
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          field_simp [hΔ]
          dsimp [Δ]; ring
      right_inv := fun y => by
        ext i; fin_cases i
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          field_simp [hΔ]
          dsimp [Δ]; ring
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          field_simp [hΔ]
          dsimp [Δ]; ring
      map_add' := fun x y => by simp [add_smul]; abel
      map_smul' := fun r x => by simp [smul_add, smul_smul] }
  let φ : (ℝ × ℝ) ≃ₜ EuclideanSpace ℝ (Fin 2) :=
    g.toContinuousLinearEquiv.toHomeomorph.trans (Homeomorph.addRight a)
  let U : Set (ℝ × ℝ) := {x | 0 < x.1 ∧ 0 < x.2 ∧ x.1 + x.2 < 1}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_const continuous_snd).inter
      (isOpen_lt (continuous_fst.add continuous_snd) continuous_const))
  have hU_sub : φ '' U ⊆ convexHull ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) := by
    rintro y ⟨⟨s, t⟩, ⟨hs, ht, hst⟩, rfl⟩
    have ha : a ∈ convexHull ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) :=
      subset_convexHull _ _ (Or.inl rfl)
    have hb : b ∈ convexHull ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) :=
      subset_convexHull _ _ (Or.inr (Or.inl rfl))
    have hc : c ∈ convexHull ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) :=
      subset_convexHull _ _ (Or.inr (Or.inr rfl))
    have hst_pos : 0 < s + t := by linarith
    have hbc : (s / (s + t)) • b + (t / (s + t)) • c ∈
        convexHull ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) :=
      convex_convexHull ℝ _ hb hc (div_nonneg hs.le hst_pos.le) (div_nonneg ht.le hst_pos.le)
        (by field_simp [hst_pos.ne'])
    have hcomb := convex_convexHull ℝ _ ha hbc (by linarith : 0 ≤ 1 - s - t) hst_pos.le (by linarith)
    convert hcomb using 1
    change s • (b - a) + t • (c - a) + a =
      (1 - s - t) • a + (s + t) • ((s / (s + t)) • b + (t / (s + t)) • c)
    rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hst_pos.ne',
      mul_div_cancel₀ _ hst_pos.ne']
    module
  have hmem_U : (c1, c2) ∈ U := ⟨hc1, hc2, by linarith⟩
  have hpt : φ (c1, c2) = c0 • a + c1 • b + c2 • c := by
    have hc0_eq : c0 = 1 - c1 - c2 := by linarith
    change c1 • (b - a) + c2 • (c - a) + a = c0 • a + c1 • b + c2 • c
    rw [hc0_eq]
    module
  rw [← hpt]
  have hmem_int : φ (c1, c2) ∈ interior (φ '' U) := by
    rw [(φ.isOpen_image.mpr hU_open).interior_eq]
    exact ⟨(c1, c2), hmem_U, rfl⟩
  exact interior_mono hU_sub hmem_int

private lemma im_eq_zero_of_re_mul_conj_eq_zero {a b c : ℂ} (hb : b ≠ 0)
    (hab : (a * star b).re = 0) (hcb : (c * star b).re = 0) : (a * star c).im = 0 := by
  have ha : a * star b = Complex.I * ((a * star b).im : ℂ) := by
    apply Complex.ext
    · simpa [Complex.I_re, Complex.I_im] using hab
    · simp [Complex.I_re, Complex.I_im]
  have hc : c * star b = Complex.I * ((c * star b).im : ℂ) := by
    apply Complex.ext
    · simpa [Complex.I_re, Complex.I_im] using hcb
    · simp [Complex.I_re, Complex.I_im]
  have hbb : b * star b = (Complex.normSq b : ℂ) := by rw [Complex.star_def, Complex.mul_conj]
  have hnsq : Complex.normSq b ≠ 0 := (Complex.normSq_pos.mpr hb).ne'
  have hprod : a * star c * (Complex.normSq b : ℂ) = (a * star b) * star (c * star b) := by
    rw [star_mul, star_star, ← hbb]; ring
  have him : ((a * star c) * (Complex.normSq b : ℂ)).im = 0 := by
    rw [hprod, ha, hc, star_mul, Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
    simp only [Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.neg_re,
      Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [mul_comm, Complex.im_ofReal_mul, mul_eq_zero] at him
  exact him.resolve_left hnsq

private lemma cross_ratio_poly_im_zero {r ε₀ d0 d1 d2 d3 : ℝ}
    (hε₀_sq : ε₀ ^ 2 = 1) (hd_opp : d0 * d2 = d1 * d3) (hr_opp : r ^ 2 = d0 * d2) :
    ((((r : ℂ) - Complex.I * ((ε₀ * d1 : ℝ) : ℂ)) * ((r : ℂ) - Complex.I * ((ε₀ * d2 : ℝ) : ℂ)) *
        ((r : ℂ) + Complex.I * ((ε₀ * d1 : ℝ) : ℂ)) -
        ((r : ℂ) + Complex.I * ((ε₀ * d3 : ℝ) : ℂ)) * ((r : ℂ) + Complex.I * ((ε₀ * d2 : ℝ) : ℂ)) *
        ((r : ℂ) + Complex.I * ((ε₀ * d1 : ℝ) : ℂ))) *
      (((r : ℂ) + Complex.I * ((ε₀ * d2 : ℝ) : ℂ)) * ((r : ℂ) - Complex.I * ((ε₀ * d2 : ℝ) : ℂ)) *
        ((r : ℂ) - Complex.I * ((ε₀ * d1 : ℝ) : ℂ)) -
        ((r : ℂ) - Complex.I * ((ε₀ * d3 : ℝ) : ℂ)) * ((r : ℂ) - Complex.I * ((ε₀ * d2 : ℝ) : ℂ)) *
        ((r : ℂ) - Complex.I * ((ε₀ * d1 : ℝ) : ℂ))) *
      (((r : ℂ) + Complex.I * ((ε₀ * d2 : ℝ) : ℂ)) * ((r : ℂ) + Complex.I * ((ε₀ * d1 : ℝ) : ℂ)) -
        ((r : ℂ) - Complex.I * ((ε₀ * d1 : ℝ) : ℂ)) * ((r : ℂ) - Complex.I * ((ε₀ * d0 : ℝ) : ℂ))) *
      (((r : ℂ) - Complex.I * ((ε₀ * d1 : ℝ) : ℂ)) - ((r : ℂ) + Complex.I * ((ε₀ * d0 : ℝ) : ℂ))) *
      ((r : ℂ) + Complex.I * ((ε₀ * d1 : ℝ) : ℂ))).im = 0 := by
  let A : ℂ := (((r : ℂ) - Complex.I * ((ε₀ * d1 : ℝ) : ℂ)) * ((r : ℂ) - Complex.I * ((ε₀ * d2 : ℝ) : ℂ)) -
      ((r : ℂ) + Complex.I * ((ε₀ * d3 : ℝ) : ℂ)) * ((r : ℂ) + Complex.I * ((ε₀ * d2 : ℝ) : ℂ))) *
      ((r : ℂ) - Complex.I * ((ε₀ * d2 : ℝ) : ℂ))
  let B : ℂ := (((r : ℂ) + Complex.I * ((ε₀ * d2 : ℝ) : ℂ)) * ((r : ℂ) + Complex.I * ((ε₀ * d1 : ℝ) : ℂ)) -
      ((r : ℂ) - Complex.I * ((ε₀ * d1 : ℝ) : ℂ)) * ((r : ℂ) - Complex.I * ((ε₀ * d0 : ℝ) : ℂ))) *
      ((r : ℂ) + Complex.I * ((ε₀ * d1 : ℝ) : ℂ))
  let R : ℝ := (r ^ 2 + d1 ^ 2) * (d2 + d3) * (d0 + d1)
  have hfactor :
      (((r : ℂ) - Complex.I * ((ε₀ * d1 : ℝ) : ℂ)) * ((r : ℂ) - Complex.I * ((ε₀ * d2 : ℝ) : ℂ)) *
          ((r : ℂ) + Complex.I * ((ε₀ * d1 : ℝ) : ℂ)) -
          ((r : ℂ) + Complex.I * ((ε₀ * d3 : ℝ) : ℂ)) * ((r : ℂ) + Complex.I * ((ε₀ * d2 : ℝ) : ℂ)) *
          ((r : ℂ) + Complex.I * ((ε₀ * d1 : ℝ) : ℂ))) *
        (((r : ℂ) + Complex.I * ((ε₀ * d2 : ℝ) : ℂ)) * ((r : ℂ) - Complex.I * ((ε₀ * d2 : ℝ) : ℂ)) *
          ((r : ℂ) - Complex.I * ((ε₀ * d1 : ℝ) : ℂ)) -
          ((r : ℂ) - Complex.I * ((ε₀ * d3 : ℝ) : ℂ)) * ((r : ℂ) - Complex.I * ((ε₀ * d2 : ℝ) : ℂ)) *
          ((r : ℂ) - Complex.I * ((ε₀ * d1 : ℝ) : ℂ))) *
        (((r : ℂ) + Complex.I * ((ε₀ * d2 : ℝ) : ℂ)) * ((r : ℂ) + Complex.I * ((ε₀ * d1 : ℝ) : ℂ)) -
          ((r : ℂ) - Complex.I * ((ε₀ * d1 : ℝ) : ℂ)) * ((r : ℂ) - Complex.I * ((ε₀ * d0 : ℝ) : ℂ))) *
        (((r : ℂ) - Complex.I * ((ε₀ * d1 : ℝ) : ℂ)) - ((r : ℂ) + Complex.I * ((ε₀ * d0 : ℝ) : ℂ))) *
        ((r : ℂ) + Complex.I * ((ε₀ * d1 : ℝ) : ℂ)) =
      (R : ℂ) * (A * B) := by
    dsimp [A, B, R]
    have hε : ((ε₀ : ℂ) ^ 2) = 1 := by exact_mod_cast hε₀_sq
    push_cast
    have h1 : ((r : ℂ) + Complex.I * ((ε₀ : ℂ) * (d1 : ℂ))) *
        ((r : ℂ) - Complex.I * ((ε₀ : ℂ) * (d1 : ℂ))) = (r : ℂ) ^ 2 + (d1 : ℂ) ^ 2 := by
      calc ((r : ℂ) + Complex.I * ((ε₀ : ℂ) * (d1 : ℂ))) *
            ((r : ℂ) - Complex.I * ((ε₀ : ℂ) * (d1 : ℂ)))
          = (r : ℂ) ^ 2 - Complex.I ^ 2 * (ε₀ : ℂ) ^ 2 * (d1 : ℂ) ^ 2 := by ring
        _ = (r : ℂ) ^ 2 + (d1 : ℂ) ^ 2 := by rw [Complex.I_sq, hε]; ring
    have h2 : (Complex.I * ((ε₀ : ℂ) * ((d2 : ℂ) + (d3 : ℂ)))) *
        (-Complex.I * ((ε₀ : ℂ) * ((d0 : ℂ) + (d1 : ℂ)))) =
        ((d2 : ℂ) + (d3 : ℂ)) * ((d0 : ℂ) + (d1 : ℂ)) := by
      calc (Complex.I * ((ε₀ : ℂ) * ((d2 : ℂ) + (d3 : ℂ)))) *
            (-Complex.I * ((ε₀ : ℂ) * ((d0 : ℂ) + (d1 : ℂ))))
          = -(Complex.I ^ 2) * (ε₀ : ℂ) ^ 2 * ((d2 : ℂ) + (d3 : ℂ)) * ((d0 : ℂ) + (d1 : ℂ)) := by ring
        _ = ((d2 : ℂ) + (d3 : ℂ)) * ((d0 : ℂ) + (d1 : ℂ)) := by rw [Complex.I_sq, hε]; ring
    calc (((r : ℂ) - Complex.I * ((ε₀ : ℂ) * (d1 : ℂ))) *
            ((r : ℂ) - Complex.I * ((ε₀ : ℂ) * (d2 : ℂ))) *
            ((r : ℂ) + Complex.I * ((ε₀ : ℂ) * (d1 : ℂ))) -
            ((r : ℂ) + Complex.I * ((ε₀ : ℂ) * (d3 : ℂ))) *
            ((r : ℂ) + Complex.I * ((ε₀ : ℂ) * (d2 : ℂ))) *
            ((r : ℂ) + Complex.I * ((ε₀ : ℂ) * (d1 : ℂ)))) *
          (((r : ℂ) + Complex.I * ((ε₀ : ℂ) * (d2 : ℂ))) *
            ((r : ℂ) - Complex.I * ((ε₀ : ℂ) * (d2 : ℂ))) *
            ((r : ℂ) - Complex.I * ((ε₀ : ℂ) * (d1 : ℂ))) -
            ((r : ℂ) - Complex.I * ((ε₀ : ℂ) * (d3 : ℂ))) *
            ((r : ℂ) - Complex.I * ((ε₀ : ℂ) * (d2 : ℂ))) *
            ((r : ℂ) - Complex.I * ((ε₀ : ℂ) * (d1 : ℂ)))) *
          (((r : ℂ) + Complex.I * ((ε₀ : ℂ) * (d2 : ℂ))) *
            ((r : ℂ) + Complex.I * ((ε₀ : ℂ) * (d1 : ℂ))) -
            ((r : ℂ) - Complex.I * ((ε₀ : ℂ) * (d1 : ℂ))) *
            ((r : ℂ) - Complex.I * ((ε₀ : ℂ) * (d0 : ℂ)))) *
          (((r : ℂ) - Complex.I * ((ε₀ : ℂ) * (d1 : ℂ))) -
            ((r : ℂ) + Complex.I * ((ε₀ : ℂ) * (d0 : ℂ)))) *
          ((r : ℂ) + Complex.I * ((ε₀ : ℂ) * (d1 : ℂ)))
        = (((r : ℂ) + Complex.I * ((ε₀ : ℂ) * (d1 : ℂ))) *
            ((r : ℂ) - Complex.I * ((ε₀ : ℂ) * (d1 : ℂ)))) *
          ((Complex.I * ((ε₀ : ℂ) * ((d2 : ℂ) + (d3 : ℂ)))) *
            (-Complex.I * ((ε₀ : ℂ) * ((d0 : ℂ) + (d1 : ℂ))))) *
          ((((r : ℂ) - Complex.I * ((ε₀ : ℂ) * (d1 : ℂ))) *
              ((r : ℂ) - Complex.I * ((ε₀ : ℂ) * (d2 : ℂ))) -
              ((r : ℂ) + Complex.I * ((ε₀ : ℂ) * (d3 : ℂ))) *
              ((r : ℂ) + Complex.I * ((ε₀ : ℂ) * (d2 : ℂ)))) *
            ((r : ℂ) - Complex.I * ((ε₀ : ℂ) * (d2 : ℂ))) *
            ((((r : ℂ) + Complex.I * ((ε₀ : ℂ) * (d2 : ℂ))) *
              ((r : ℂ) + Complex.I * ((ε₀ : ℂ) * (d1 : ℂ))) -
              ((r : ℂ) - Complex.I * ((ε₀ : ℂ) * (d1 : ℂ))) *
              ((r : ℂ) - Complex.I * ((ε₀ : ℂ) * (d0 : ℂ)))) *
              ((r : ℂ) + Complex.I * ((ε₀ : ℂ) * (d1 : ℂ))))) := by ring
      _ = ((r : ℂ) ^ 2 + (d1 : ℂ) ^ 2) * (((d2 : ℂ) + (d3 : ℂ)) * ((d0 : ℂ) + (d1 : ℂ))) * _ := by
          rw [h1, h2]
      _ = ((r : ℂ) ^ 2 + (d1 : ℂ) ^ 2) * ((d2 : ℂ) + (d3 : ℂ)) * ((d0 : ℂ) + (d1 : ℂ)) * _ := by
          ring
  have hAB_im : (A * B).im = 0 := by
    have hε3 : ε₀ ^ 3 = ε₀ := by rw [pow_succ, hε₀_sq, one_mul]
    have hAre : A.re = -2 * r * d2 * (d1 + d2) := by
      dsimp [A]; simp [Complex.mul_re, Complex.mul_im]; ring_nf; simp only [hε₀_sq]; ring
    have hBre : B.re = -2 * r * d1 * (d1 + d2) := by
      dsimp [B]; simp [Complex.mul_re, Complex.mul_im]; ring_nf; simp only [hε₀_sq]; ring
    have hAim : A.im = -ε₀ * d2 * (d2 * d3 - d1 * d2 + d0 * d1 + 2 * d0 * d2 + d0 * d3) := by
      dsimp [A]; simp [Complex.mul_re, Complex.mul_im]; ring_nf; simp only [hε3, hr_opp]; ring
    have hBim : B.im = ε₀ * d1 * (d0 * d1 - d1 * d2 + d0 * d3 + 2 * d1 * d3 + d2 * d3) := by
      dsimp [B]; simp [Complex.mul_re, Complex.mul_im]
      ring_nf; simp only [hε3, hr_opp, hd_opp]; ring
    rw [Complex.mul_im, hAre, hBre, hAim, hBim]
    linear_combination 4 * r * ε₀ * d1 * d2 * (d1 + d2) * hd_opp
  rw [hfactor, Complex.im_ofReal_mul, hAB_im, mul_zero]

private lemma hsl_sr_neg_aux (z u I_c : ZMod 4 → ℂ) (s_l s_r : ZMod 4 → ℝ) (r : ℝ)
    (hz_ul : ∀ i, z i = ((r : ℂ) + Complex.I * (s_l i : ℂ)) * u i)
    (hz_ur : ∀ i, z (i + 1) = ((r : ℂ) + Complex.I * (s_r i : ℂ)) * u i)
    (hI_i : ∀ i, I_c i = (r : ℂ) * u i)
    (hsl_ne0 : ∀ i, s_l i ≠ 0) (hsr_ne0 : ∀ i, s_r i ≠ 0)
    (hne_z : ∀ i, z i ≠ z (i + 1))
    (hside_re : ∀ j, (z j * star (u j)).re = r ∧ (z (j + 1) * star (u j)).re = r)
    (hside_lt : ∀ j k, k ≠ j → k ≠ j + 1 → (z k * star (u j)).re < r)
    (hI_half : ∀ i j, (I_c i * star (u j)).re ≤ r) :
    ∀ i : ZMod 4, s_l i * s_r i < 0 := by
  have hzmod_ne1 : ∀ i : ZMod 4, i ≠ i + 1 := by decide
  have hzmod_ne2 : ∀ i : ZMod 4, i ≠ i + 2 := by decide
  intro i
  by_contra hge
  push Not at hge
  have hprod_pos : 0 < s_l i * s_r i := lt_of_le_of_ne hge (Ne.symm (mul_ne_zero (hsl_ne0 i) (hsr_ne0 i)))
  rcases le_or_gt |s_l i| |s_r i| with hle | hgt
  · let t : ℝ := s_l i / s_r i
    have ht0 : 0 < t := by
      dsimp [t]
      rw [← mul_div_mul_right (s_l i) (s_r i) (hsr_ne0 i)]
      exact div_pos hprod_pos (mul_self_pos.mpr (hsr_ne0 i))
    have ht1 : t ≤ 1 := by
      have : |t| ≤ 1 := by
        dsimp [t]; rw [abs_div, div_le_one (abs_pos.mpr (hsr_ne0 i))]; exact hle
      exact le_trans (le_abs_self t) this
    have ht_lt1 : t < 1 := by
      refine lt_of_le_of_ne ht1 ?_
      intro heq1
      have hsr_l : s_l i = s_r i := by dsimp [t] at heq1; exact (div_eq_one_iff_eq (hsr_ne0 i)).mp heq1
      exact hne_z i (by rw [hz_ul i, hz_ur i, hsr_l])
    have hI_re_eq : I_c i = ((1 / (1 - t) : ℝ) : ℂ) * z i - ((t / (1 - t) : ℝ) : ℂ) * z (i + 1) := by
      have hsr_eq : s_l i = t * s_r i := by dsimp [t]; rw [div_mul_cancel₀ _ (hsr_ne0 i)]
      have h1tR : 1 - t ≠ 0 := by linarith
      have hcoeff : 1 / (1 - t) - t / (1 - t) = 1 := by field_simp [h1tR]
      rw [hz_ul i, hz_ur i, hI_i i, hsr_eq]
      have h_alg : ((1 / (1 - t) : ℝ) : ℂ) * ((r + Complex.I * ((t * s_r i : ℝ) : ℂ)) * u i) -
          ((t / (1 - t) : ℝ) : ℂ) * ((r + Complex.I * s_r i) * u i) =
          (((1 / (1 - t) - t / (1 - t)) * r : ℝ) : ℂ) * u i := by push_cast; ring
      rw [h_alg, hcoeff, one_mul]
    have h1 : (I_c i * star (u (i - 1))).re =
        (1 / (1 - t)) * (z i * star (u (i - 1))).re - (t / (1 - t)) * (z (i + 1) * star (u (i - 1))).re := by
      rw [hI_re_eq, sub_mul, mul_assoc, mul_assoc, Complex.sub_re, Complex.re_ofReal_mul,
        Complex.re_ofReal_mul]
    have hre_i : (z i * star (u (i - 1))).re = r := by
      have := (hside_re (i - 1)).2; rw [sub_add_cancel] at this; exact this
    have hre_i1 : (z (i + 1) * star (u (i - 1))).re < r :=
      hside_lt (i - 1) (i + 1)
        (by rw [show i + 1 = (i - 1) + 2 by ring]; exact (hzmod_ne2 (i - 1)).symm)
        (by rw [sub_add_cancel]; exact (hzmod_ne1 i).symm)
    have hgt_r : r < (I_c i * star (u (i - 1))).re := by
      rw [h1, hre_i]
      have hdiff_id : (1 / (1 - t)) * r - (t / (1 - t)) * (z (i + 1) * star (u (i - 1))).re - r =
          (t / (1 - t)) * (r - (z (i + 1) * star (u (i - 1))).re) := by
        field_simp [show (1 - t : ℝ) ≠ 0 by linarith]; ring
      have hpos : 0 < (t / (1 - t)) * (r - (z (i + 1) * star (u (i - 1))).re) :=
        mul_pos (div_pos ht0 (by linarith)) (sub_pos.mpr hre_i1)
      linarith
    exact absurd hgt_r (not_lt.mpr (hI_half i (i - 1)))
  · let t : ℝ := s_r i / s_l i
    have ht0 : 0 < t := by
      dsimp [t]
      rw [← mul_div_mul_right (s_r i) (s_l i) (hsl_ne0 i)]
      exact div_pos (by rw [mul_comm]; exact hprod_pos) (mul_self_pos.mpr (hsl_ne0 i))
    have ht_lt1 : t < 1 := by
      have : |t| < 1 := by
        dsimp [t]; rw [abs_div, div_lt_one (abs_pos.mpr (hsl_ne0 i))]; exact hgt
      exact lt_of_le_of_lt (le_abs_self t) this
    have hI_re_eq : I_c i = ((1 / (1 - t) : ℝ) : ℂ) * z (i + 1) - ((t / (1 - t) : ℝ) : ℂ) * z i := by
      have hsr_eq : s_r i = t * s_l i := by dsimp [t]; rw [div_mul_cancel₀ _ (hsl_ne0 i)]
      have h1tR : 1 - t ≠ 0 := by linarith
      have hcoeff : 1 / (1 - t) - t / (1 - t) = 1 := by field_simp [h1tR]
      rw [hz_ul i, hz_ur i, hI_i i, hsr_eq]
      have h_alg : ((1 / (1 - t) : ℝ) : ℂ) * ((r + Complex.I * ((t * s_l i : ℝ) : ℂ)) * u i) -
          ((t / (1 - t) : ℝ) : ℂ) * ((r + Complex.I * s_l i) * u i) =
          (((1 / (1 - t) - t / (1 - t)) * r : ℝ) : ℂ) * u i := by push_cast; ring
      rw [h_alg, hcoeff, one_mul]
    have h1 : (I_c i * star (u (i + 1))).re =
        (1 / (1 - t)) * (z (i + 1) * star (u (i + 1))).re - (t / (1 - t)) * (z i * star (u (i + 1))).re := by
      rw [hI_re_eq, sub_mul, mul_assoc, mul_assoc, Complex.sub_re, Complex.re_ofReal_mul,
        Complex.re_ofReal_mul]
    have hre_i1 : (z (i + 1) * star (u (i + 1))).re = r := (hside_re (i + 1)).1
    have hre_i : (z i * star (u (i + 1))).re < r :=
      hside_lt (i + 1) i (hzmod_ne1 i)
        (by rw [add_assoc, show (1 + 1 : ZMod 4) = 2 by decide]; exact hzmod_ne2 i)
    have hgt_r : r < (I_c i * star (u (i + 1))).re := by
      rw [h1, hre_i1]
      have hdiff_id : (1 / (1 - t)) * r - (t / (1 - t)) * (z i * star (u (i + 1))).re - r =
          (t / (1 - t)) * (r - (z i * star (u (i + 1))).re) := by
        field_simp [show (1 - t : ℝ) ≠ 0 by linarith]; ring
      have hpos : 0 < (t / (1 - t)) * (r - (z i * star (u (i + 1))).re) :=
        mul_pos (div_pos ht0 (by linarith)) (sub_pos.mpr hre_i)
      linarith
    exact absurd hgt_r (not_lt.mpr (hI_half i (i + 1)))

private lemma unit78_cross_ratio_im_zero (r ε₀ : ℝ) (hr : 0 < r) (hε₀_sq : ε₀ ^ 2 = 1)
    (d : ZMod 4 → ℝ) (hd_opp : d 0 * d 2 = d 1 * d 3) (hr_opp : r ^ 2 = d 0 * d 2)
    (z u : ZMod 4 → ℂ) (hu_norm : ∀ k, ‖u k‖ = 1)
    (hz_ul : ∀ i, z i = ((r : ℂ) + Complex.I * ((-(ε₀ * d i) : ℝ) : ℂ)) * u i)
    (hz_ur : ∀ i, z (i + 1) = ((r : ℂ) + Complex.I * ((ε₀ * d (i + 1) : ℝ) : ℂ)) * u i)
    (hu_step : ∀ k : ZMod 4, ((r : ℂ) + Complex.I * ((ε₀ * d (k + 1) : ℝ) : ℂ)) * u k =
      ((r : ℂ) - Complex.I * ((ε₀ * d (k + 1) : ℝ) : ℂ)) * u (k + 1)) :
    ((z 1 - z 3) * star (z 2 - z 3) * (z 2 - z 0) * star (z 1 - z 0)).im = 0 := by
  let D1 : ℂ := (r : ℂ) - Complex.I * ((ε₀ * d 1 : ℝ) : ℂ)
  let D2 : ℂ := (r : ℂ) - Complex.I * ((ε₀ * d 2 : ℝ) : ℂ)
  have hD1_ne : D1 ≠ 0 := fun h => by
    have := congr_arg Complex.re h; simp [D1] at this; linarith
  have hD2_ne : D2 ≠ 0 := fun h => by
    have := congr_arg Complex.re h; simp [D2] at this; linarith
  have hu1_eq : D1 * u 1 = ((r : ℂ) + Complex.I * ((ε₀ * d 1 : ℝ) : ℂ)) * u 0 := (hu_step 0).symm
  have hu2_eq : D2 * u 2 = ((r : ℂ) + Complex.I * ((ε₀ * d 2 : ℝ) : ℂ)) * u 1 := (hu_step 1).symm
  have hz0_eq : z 0 = ((r : ℂ) - Complex.I * ((ε₀ * d 0 : ℝ) : ℂ)) * u 0 := by
    rw [hz_ul 0]; push_cast; ring
  have hz1_eq : z 1 = ((r : ℂ) + Complex.I * ((ε₀ * d 1 : ℝ) : ℂ)) * u 0 := by
    have := hz_ur 0; push_cast at this ⊢; exact this
  have hz2_eq : D1 * z 2 = ((r : ℂ) + Complex.I * ((ε₀ * d 2 : ℝ) : ℂ)) *
      ((r : ℂ) + Complex.I * ((ε₀ * d 1 : ℝ) : ℂ)) * u 0 := by
    have h := hz_ur 1
    rw [show (1 + 1 : ZMod 4) = 2 by decide] at h
    calc D1 * z 2 = D1 * (((r : ℂ) + Complex.I * ((ε₀ * d 2 : ℝ) : ℂ)) * u 1) := by rw [h]
      _ = ((r : ℂ) + Complex.I * ((ε₀ * d 2 : ℝ) : ℂ)) * (D1 * u 1) := by ring
      _ = _ := by rw [hu1_eq]; ring
  have hz3_eq : D1 * D2 * z 3 = ((r : ℂ) + Complex.I * ((ε₀ * d 3 : ℝ) : ℂ)) *
      ((r : ℂ) + Complex.I * ((ε₀ * d 2 : ℝ) : ℂ)) *
      ((r : ℂ) + Complex.I * ((ε₀ * d 1 : ℝ) : ℂ)) * u 0 := by
    have h := hz_ur 2
    rw [show (2 + 1 : ZMod 4) = 3 by decide] at h
    calc D1 * D2 * z 3 = D1 * D2 * (((r : ℂ) + Complex.I * ((ε₀ * d 3 : ℝ) : ℂ)) * u 2) := by rw [h]
      _ = ((r : ℂ) + Complex.I * ((ε₀ * d 3 : ℝ) : ℂ)) * (D1 * (D2 * u 2)) := by ring
      _ = ((r : ℂ) + Complex.I * ((ε₀ * d 3 : ℝ) : ℂ)) *
            (D1 * (((r : ℂ) + Complex.I * ((ε₀ * d 2 : ℝ) : ℂ)) * u 1)) := by rw [hu2_eq]
      _ = ((r : ℂ) + Complex.I * ((ε₀ * d 3 : ℝ) : ℂ)) *
            ((r : ℂ) + Complex.I * ((ε₀ * d 2 : ℝ) : ℂ)) * (D1 * u 1) := by ring
      _ = _ := by rw [hu1_eq]; ring
  let N : ℝ := Complex.normSq D1 ^ 2 * Complex.normSq D2
  have hN_pos : 0 < N := mul_pos (pow_pos (Complex.normSq_pos.mpr hD1_ne) 2) (Complex.normSq_pos.mpr hD2_ne)
  have hN_eq : (N : ℂ) = D1 * star D1 * (D1 * star D1) * (D2 * star D2) := by
    dsimp [N]
    have h1 : (Complex.normSq D1 : ℂ) = D1 * star D1 := by rw [Complex.star_def, Complex.mul_conj]
    have h2 : (Complex.normSq D2 : ℂ) = D2 * star D2 := by rw [Complex.star_def, Complex.mul_conj]
    push_cast; rw [h1, h2]; simp only [Complex.star_def]; ring
  have hu0_sq : u 0 * star (u 0) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, ← Complex.sq_norm, hu_norm 0]; norm_num
  let P1 : ℂ := D1 * D2 * (z 1 - z 3)
  let P2 : ℂ := D1 * D2 * (z 2 - z 3)
  let P3 : ℂ := D1 * (z 2 - z 0)
  let P4 : ℂ := z 1 - z 0
  have hprod_N : ((z 1 - z 3) * star (z 2 - z 3) * (z 2 - z 0) * star (z 1 - z 0)) * (N : ℂ) =
      P1 * star P2 * P3 * star P4 * star D1 := by
    dsimp [P1, P2, P3, P4]
    rw [hN_eq]
    simp only [Complex.star_def, map_mul]
    ring
  have hP1 : P1 = (D1 * D2 * ((r : ℂ) + Complex.I * ((ε₀ * d 1 : ℝ) : ℂ)) -
      ((r : ℂ) + Complex.I * ((ε₀ * d 3 : ℝ) : ℂ)) *
      ((r : ℂ) + Complex.I * ((ε₀ * d 2 : ℝ) : ℂ)) *
      ((r : ℂ) + Complex.I * ((ε₀ * d 1 : ℝ) : ℂ))) * u 0 := by
    dsimp [P1]; rw [mul_sub, hz3_eq, hz1_eq]; ring
  have hP2 : P2 = (D2 * ((r : ℂ) + Complex.I * ((ε₀ * d 2 : ℝ) : ℂ)) *
      ((r : ℂ) + Complex.I * ((ε₀ * d 1 : ℝ) : ℂ)) -
      ((r : ℂ) + Complex.I * ((ε₀ * d 3 : ℝ) : ℂ)) *
      ((r : ℂ) + Complex.I * ((ε₀ * d 2 : ℝ) : ℂ)) *
      ((r : ℂ) + Complex.I * ((ε₀ * d 1 : ℝ) : ℂ))) * u 0 := by
    dsimp [P2]; rw [mul_sub, hz3_eq, show D1 * D2 * z 2 = D2 * (D1 * z 2) by ring, hz2_eq]; ring
  have hP3 : P3 = (((r : ℂ) + Complex.I * ((ε₀ * d 2 : ℝ) : ℂ)) *
      ((r : ℂ) + Complex.I * ((ε₀ * d 1 : ℝ) : ℂ)) -
      D1 * ((r : ℂ) - Complex.I * ((ε₀ * d 0 : ℝ) : ℂ))) * u 0 := by
    dsimp [P3]; rw [mul_sub, hz2_eq, hz0_eq]; ring
  have hP4 : P4 = (((r : ℂ) + Complex.I * ((ε₀ * d 1 : ℝ) : ℂ)) -
      ((r : ℂ) - Complex.I * ((ε₀ * d 0 : ℝ) : ℂ))) * u 0 := by
    dsimp [P4]; rw [hz1_eq, hz0_eq]; ring
  have him_N : (((z 1 - z 3) * star (z 2 - z 3) * (z 2 - z 0) * star (z 1 - z 0)) * (N : ℂ)).im = 0 := by
    rw [hprod_N, hP1, hP2, hP3, hP4]
    simp only [star_mul]
    have hu_factor : ∀ A B C E F : ℂ,
        (A * u 0) * (star (u 0) * B) * (C * u 0) * (star (u 0) * E) * F =
        A * B * C * E * F * (u 0 * star (u 0)) ^ 2 := fun A B C E F => by ring
    rw [hu_factor, hu0_sq, one_pow, mul_one]
    dsimp [D1, D2]
    simp only [map_sub, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    convert cross_ratio_poly_im_zero hε₀_sq hd_opp hr_opp using 2
    ring
  rw [mul_comm, Complex.im_ofReal_mul, mul_eq_zero] at him_N
  exact him_N.resolve_left hN_pos.ne'

private lemma unit78_hcov (L : ZMod 4 → EuclideanSpace ℝ (Fin 2))
    (S : Set (EuclideanSpace ℝ (Fin 2))) (S_def : S = {L i | i : ZMod 4})
    (O : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (hO_mem : O ∈ convexHull ℝ S) (hr : 0 < r)
    (z u : ZMod 4 → ℂ) (d : ZMod 4 → ℝ) (ε₀ : ℝ)
    (hz : ∀ k, z k = toC (L k - O))
    (hd_pos : ∀ k, 0 < d k) (hε₀_sq : ε₀ ^ 2 = 1)
    (hz_adj_im : ∀ i : ZMod 4, (z i * star (z (i + 1))).im = -ε₀ * r * (d i + d (i + 1)))
    (hside_re : ∀ j, (z j * star (u j)).re = r ∧ (z (j + 1) * star (u j)).re = r)
    (hhalf_plane : ∀ j k, (z k * star (u j)).re ≤ r) :
    convexHull ℝ S = ⋃ i : ZMod 4, convexHull ℝ ({O, L i, L (i + 1)} : Set (EuclideanSpace ℝ (Fin 2))) := by
  apply Set.Subset.antisymm
  · intro y hy
    by_cases hyO : y = O
    · subst hyO
      exact Set.mem_iUnion.mpr ⟨0, subset_convexHull _ _ (Or.inl rfl)⟩
    · -- Check which sector y - O lies in using (toC (y - O) * star (z i)).im
      let w : ℂ := toC (y - O)
      have hw0 : w ≠ 0 := by
        intro h0; apply hyO
        have : ‖y - O‖ = 0 := by rw [← toC_norm]; dsimp [w] at h0; rw [h0, norm_zero]
        exact sub_eq_zero.mp (norm_eq_zero.mp this)
      -- For each i, let α_i = -(ε₀ * (w * star (z (i + 1))).im) and β_i = (ε₀ * (w * star (z i)).im)?
      -- Actually, w * star (z i) has im = ...; note z i * star (z (i+1)) has im = -ε₀ * r * (d_i + d_{i+1})!
      -- So ε₀ * (z (i + 1) * star (z i)).im > 0!
      -- Therefore, for any w, w = a * z i + b * z (i + 1) where
      -- a = (w * star (z (i+1))).im / (z i * star (z (i+1))).im
      -- b = (z i * star w).im / (z i * star (z (i+1))).im = -(w * star (z i)).im / (z i * star (z (i+1))).im!
      -- Since -ε₀ * (z i * star (z (i+1))).im > 0,
      -- a ≥ 0 ↔ ε₀ * (w * star (z (i+1))).im ≤ 0 ↔ -ε₀ * (w * star (z (i+1))).im ≥ 0
      -- b ≥ 0 ↔ -ε₀ * (w * star (z i)).im ≤ 0 ↔ ε₀ * (w * star (z i)).im ≥ 0!
      -- Let sgn i := ε₀ * (w * star (z i)).im.
      -- Can sgn i be < 0 for all i? No, if sgn i > 0 for all i or < 0 for all i:
      -- Wait: ∑ i, z i * ...? Even simpler: there exists i with sgn i ≥ 0 and sgn (i + 1) ≤ 0!
      -- Why? Because if sgn is never ≥ 0 then all sgn < 0? Wait: can all sgn i ≥ 0?
      -- If all sgn i ≥ 0 (or all ≤ 0), then w is in an open half-plane where all z i lie? No, O ∈ conv S!
      -- Since O ∈ conv S, O = ∑ c_k L_k with c_k ≥ 0, ∑ c_k = 1, so ∑ c_k z k = 0, hence ∑ c_k sgn k = 0!
      -- Since c_k ≥ 0 and ∑ c_k = 1, sgn cannot be strictly > 0 for all k, nor strictly < 0 for all k!
      -- If some sgn k ≥ 0 and some sgn m ≤ 0, then moving cyclically around ZMod 4 there MUST be an i with sgn i ≥ 0 and sgn (i + 1) ≤ 0!
      let sgn : ZMod 4 → ℝ := fun i => ε₀ * (w * star (z i)).im
      have hex_ge : ∃ i : ZMod 4, 0 ≤ sgn i := by
        by_contra hno
        push Not at hno
        have hsub : convexHull ℝ S ⊆ {x | ε₀ * (w * star (toC (x - O))).im < 0} := by
          refine convexHull_min ?_ ?_
          · rw [S_def]; rintro _ ⟨k, rfl⟩; change ε₀ * (w * star (toC (L k - O))).im < 0; rw [← hz k]; exact hno k
          · intro a ha b hb s t hs ht hst
            change ε₀ * (w * star (toC (s • a + t • b - O))).im < 0
            have hsub : s • a + t • b - O = s • (a - O) + t • (b - O) := by
              calc s • a + t • b - O = s • a + t • b - (s + t) • O := by rw [hst, one_smul]
                _ = s • (a - O) + t • (b - O) := by rw [add_smul, smul_sub, smul_sub]; abel
            have him_smul : ∀ (c : ℝ) (p : EuclideanSpace ℝ (Fin 2)),
                (w * star ((c : ℂ) * toC (p - O))).im = c * (w * star (toC (p - O))).im := by
              intro c p
              rw [star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def,
                show w * (star (toC (p - O)) * (c : ℂ)) = (c : ℂ) * (w * star (toC (p - O))) by ring,
                Complex.im_ofReal_mul]
            rw [hsub, toC_add, toC_smul, toC_smul, star_add, mul_add, Complex.add_im,
              him_smul s a, him_smul t b]
            change ε₀ * (w * star (toC (a - O))).im < 0 at ha
            change ε₀ * (w * star (toC (b - O))).im < 0 at hb
            have h_neg : s * (ε₀ * (w * star (toC (a - O))).im) +
                t * (ε₀ * (w * star (toC (b - O))).im) < 0 := by
              rcases eq_or_lt_of_le hs with rfl | hs_pos
              · have ht1 : t = 1 := by linarith
                rw [ht1, zero_mul, one_mul, zero_add]; exact hb
              · nlinarith
            linarith
        have hO_lt : ε₀ * (w * star (toC (O - O))).im < 0 := hsub hO_mem
        simp [toC] at hO_lt
      have hex_le : ∃ i : ZMod 4, sgn i ≤ 0 := by
        by_contra hno
        push Not at hno
        have hsub : convexHull ℝ S ⊆ {x | 0 < ε₀ * (w * star (toC (x - O))).im} := by
          refine convexHull_min ?_ ?_
          · rw [S_def]; rintro _ ⟨k, rfl⟩; change 0 < ε₀ * (w * star (toC (L k - O))).im; rw [← hz k]; exact hno k
          · intro a ha b hb s t hs ht hst
            change 0 < ε₀ * (w * star (toC (s • a + t • b - O))).im
            have hsub : s • a + t • b - O = s • (a - O) + t • (b - O) := by
              calc s • a + t • b - O = s • a + t • b - (s + t) • O := by rw [hst, one_smul]
                _ = s • (a - O) + t • (b - O) := by rw [add_smul, smul_sub, smul_sub]; abel
            have him_smul : ∀ (c : ℝ) (p : EuclideanSpace ℝ (Fin 2)),
                (w * star ((c : ℂ) * toC (p - O))).im = c * (w * star (toC (p - O))).im := by
              intro c p
              rw [star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def,
                show w * (star (toC (p - O)) * (c : ℂ)) = (c : ℂ) * (w * star (toC (p - O))) by ring,
                Complex.im_ofReal_mul]
            rw [hsub, toC_add, toC_smul, toC_smul, star_add, mul_add, Complex.add_im,
              him_smul s a, him_smul t b]
            change 0 < ε₀ * (w * star (toC (a - O))).im at ha
            change 0 < ε₀ * (w * star (toC (b - O))).im at hb
            have h_pos : 0 < s * (ε₀ * (w * star (toC (a - O))).im) +
                t * (ε₀ * (w * star (toC (b - O))).im) := by
              rcases eq_or_lt_of_le hs with rfl | hs_pos
              · have ht1 : t = 1 := by linarith
                rw [ht1, zero_mul, one_mul, zero_add]; exact hb
              · nlinarith
            linarith
        have hO_gt : 0 < ε₀ * (w * star (toC (O - O))).im := hsub hO_mem
        simp [toC] at hO_gt
      have hex_pair : ∃ i : ZMod 4, 0 ≤ sgn i ∧ sgn (i + 1) ≤ 0 := by
        rcases hex_ge with ⟨i0, hi0⟩
        rcases hex_le with ⟨j0, hj0⟩
        by_contra hno
        push Not at hno
        have h0 : 0 ≤ sgn i0 := hi0
        have h1 : 0 ≤ sgn (i0 + 1) := (hno i0 h0).le
        have h2 : 0 ≤ sgn (i0 + 1 + 1) := (hno (i0 + 1) h1).le
        have h3 : 0 ≤ sgn (i0 + 1 + 1 + 1) := (hno (i0 + 1 + 1) h2).le
        have hj_pos : 0 < sgn j0 := by
          have h_all : ∀ x : ZMod 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by decide
          rcases h_all (j0 - i0) with h | h | h | h
          · have hj_eq : j0 = i0 := sub_eq_zero.mp h
            have h4 : i0 + 1 + 1 + 1 + 1 = i0 := by
              calc i0 + 1 + 1 + 1 + 1 = i0 + (4 : ZMod 4) := by ring
                _ = i0 := by rw [show (4 : ZMod 4) = 0 by decide, add_zero]
            rw [hj_eq, ← h4]; exact hno (i0 + 1 + 1 + 1) h3
          · have hj_eq : j0 = i0 + 1 := eq_add_of_sub_eq' h
            rw [hj_eq]; exact hno i0 h0
          · have hj_eq : j0 = i0 + 1 + 1 := by rw [eq_add_of_sub_eq' h]; ring
            rw [hj_eq]; exact hno (i0 + 1) h1
          · have hj_eq : j0 = i0 + 1 + 1 + 1 := by rw [eq_add_of_sub_eq' h]; ring
            rw [hj_eq]; exact hno (i0 + 1 + 1) h2
        linarith
      rcases hex_pair with ⟨i, hsi, hsi1⟩
      refine Set.mem_iUnion.mpr ⟨i, ?_⟩
      let D : ℝ := r * (d i + d (i + 1))
      have hD : 0 < D := mul_pos hr (add_pos (hd_pos i) (hd_pos (i + 1)))
      let a : ℝ := (-sgn (i + 1)) / D
      let b : ℝ := sgn i / D
      have ha : 0 ≤ a := div_nonneg (neg_nonneg.mpr hsi1) hD.le
      have hb : 0 ≤ b := div_nonneg hsi hD.le
      have hw_eq : w = (a : ℂ) * z i + (b : ℂ) * z (i + 1) := by
        have him_eq : (z i * star (z (i + 1))).im = -ε₀ * D := by
          dsimp [D]; rw [← Complex.star_def, hz_adj_im i]; ring
        have him_ne : (z i * star (z (i + 1))).im ≠ 0 := by
          rw [him_eq]; exact mul_ne_zero (neg_ne_zero.mpr (by intro h; rw [h] at hε₀_sq; norm_num at hε₀_sq)) hD.ne'
        apply Complex.ext
        · have hcram : (w * star (z (i + 1))).im * (z i).re - (w * star (z i)).im * (z (i + 1)).re =
              w.re * (z i * star (z (i + 1))).im := by
            simp [Complex.mul_im]; ring
          have h1 : a * (z i).re + b * (z (i + 1)).re =
              (-ε₀ * (w * star (z (i + 1))).im * (z i).re + ε₀ * (w * star (z i)).im * (z (i + 1)).re) / D := by
            dsimp [a, b, sgn]; ring
          rw [Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, h1]
          have h2 : -ε₀ * (w * star (z (i + 1))).im * (z i).re + ε₀ * (w * star (z i)).im * (z (i + 1)).re =
              w.re * D := by
            calc -ε₀ * (w * star (z (i + 1))).im * (z i).re + ε₀ * (w * star (z i)).im * (z (i + 1)).re
                = -ε₀ * ((w * star (z (i + 1))).im * (z i).re - (w * star (z i)).im * (z (i + 1)).re) := by ring
              _ = -ε₀ * (w.re * (-ε₀ * D)) := by rw [hcram, him_eq]
              _ = (ε₀ ^ 2) * (w.re * D) := by ring
              _ = w.re * D := by rw [hε₀_sq, one_mul]
          rw [h2, mul_div_cancel_right₀ _ hD.ne']
        · have hcram : (w * star (z (i + 1))).im * (z i).im - (w * star (z i)).im * (z (i + 1)).im =
              w.im * (z i * star (z (i + 1))).im := by
            simp [Complex.mul_im]; ring
          have h1 : a * (z i).im + b * (z (i + 1)).im =
              (-ε₀ * (w * star (z (i + 1))).im * (z i).im + ε₀ * (w * star (z i)).im * (z (i + 1)).im) / D := by
            dsimp [a, b, sgn]; ring
          rw [Complex.add_im, Complex.im_ofReal_mul, Complex.im_ofReal_mul, h1]
          have h2 : -ε₀ * (w * star (z (i + 1))).im * (z i).im + ε₀ * (w * star (z i)).im * (z (i + 1)).im =
              w.im * D := by
            calc -ε₀ * (w * star (z (i + 1))).im * (z i).im + ε₀ * (w * star (z i)).im * (z (i + 1)).im
                = -ε₀ * ((w * star (z (i + 1))).im * (z i).im - (w * star (z i)).im * (z (i + 1)).im) := by ring
              _ = -ε₀ * (w.im * (-ε₀ * D)) := by rw [hcram, him_eq]
              _ = (ε₀ ^ 2) * (w.im * D) := by ring
              _ = w.im * D := by rw [hε₀_sq, one_mul]
          rw [h2, mul_div_cancel_right₀ _ hD.ne']
      have hy_re_le : (w * star (u i)).re ≤ r := by
        have hsub : convexHull ℝ S ⊆ {x | (toC (x - O) * star (u i)).re ≤ r} := by
          refine convexHull_min ?_ ?_
          · rw [S_def]; rintro _ ⟨k, rfl⟩; change (toC (L k - O) * star (u i)).re ≤ r; rw [← hz k]; exact hhalf_plane i k
          · intro x hx y hy s t hs ht hst
            change (toC (s • x + t • y - O) * star (u i)).re ≤ r
            have hsub' : s • x + t • y - O = s • (x - O) + t • (y - O) := by
              calc s • x + t • y - O = s • x + t • y - (s + t) • O := by rw [hst, one_smul]
                _ = s • (x - O) + t • (y - O) := by rw [add_smul, smul_sub, smul_sub]; abel
            rw [hsub', toC_add, toC_smul, toC_smul, add_mul, mul_assoc, mul_assoc,
              Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
            change (toC (x - O) * star (u i)).re ≤ r at hx
            change (toC (y - O) * star (u i)).re ≤ r at hy
            nlinarith
        exact hsub hy
      have hab_le1 : a + b ≤ 1 := by
        have hre_ab : (w * star (u i)).re = (a + b) * r := by
          rw [hw_eq, add_mul, mul_assoc, mul_assoc, Complex.add_re, Complex.re_ofReal_mul,
            Complex.re_ofReal_mul, (hside_re i).1, (hside_re i).2]
          ring
        rw [hre_ab] at hy_re_le
        nlinarith
      have hy_eq : y = (1 - a - b) • O + a • L i + b • L (i + 1) := by
        have hyO_eq : y - O = a • (L i - O) + b • (L (i + 1) - O) := by
          have : toC (y - O) = toC (a • (L i - O) + b • (L (i + 1) - O)) := by
            rw [toC_add, toC_smul, toC_smul, ← hz i, ← hz (i + 1)]; exact hw_eq
          have h0 : ‖(y - O) - (a • (L i - O) + b • (L (i + 1) - O))‖ = 0 := by
            rw [← toC_norm, toC_sub, this, sub_self, norm_zero]
          exact sub_eq_zero.mp (norm_eq_zero.mp h0)
        rw [show y = O + (y - O) by abel, hyO_eq, smul_sub, smul_sub, sub_smul, sub_smul, one_smul]
        abel
      rw [hy_eq]
      have hO_tri : O ∈ convexHull ℝ ({O, L i, L (i + 1)} : Set (EuclideanSpace ℝ (Fin 2))) :=
        subset_convexHull _ _ (Or.inl rfl)
      have hLi_tri : L i ∈ convexHull ℝ ({O, L i, L (i + 1)} : Set (EuclideanSpace ℝ (Fin 2))) :=
        subset_convexHull _ _ (Or.inr (Or.inl rfl))
      have hLi1_tri : L (i + 1) ∈ convexHull ℝ ({O, L i, L (i + 1)} : Set (EuclideanSpace ℝ (Fin 2))) :=
        subset_convexHull _ _ (Or.inr (Or.inr rfl))
      by_cases h0ab : a + b = 0
      · have ha0 : a = 0 := by linarith
        have hb0 : b = 0 := by linarith
        simpa [ha0, hb0] using hO_tri
      · have h12 : (1 - a - b) • O + (a + b) • ((a / (a + b)) • L i + (b / (a + b)) • L (i + 1)) =
            (1 - a - b) • O + a • L i + b • L (i + 1) := by
          rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ h0ab, mul_div_cancel₀ _ h0ab, add_assoc]
        rw [← h12]
        refine convex_convexHull ℝ _ hO_tri ?_ (by linarith) (by linarith) (by linarith)
        exact convex_convexHull ℝ _ hLi_tri hLi1_tri (div_nonneg ha (by linarith))
          (div_nonneg hb (by linarith)) (by field_simp [h0ab])
  · refine Set.iUnion_subset fun i => convexHull_min ?_ (convex_convexHull ℝ S)
    rintro x (rfl | rfl | rfl)
    · exact hO_mem
    · exact subset_convexHull ℝ S (by rw [S_def]; exact ⟨i, rfl⟩)
    · exact subset_convexHull ℝ S (by rw [S_def]; exact ⟨i + 1, rfl⟩)

private lemma unit78_phase2 (L : ZMod 4 → EuclideanSpace ℝ (Fin 2))
    (S : Set (EuclideanSpace ℝ (Fin 2))) (S_def : S = {L i | i : ZMod 4})
    (harea : (MeasureTheory.volume (convexHull ℝ S)).toReal =
      Real.sqrt (dist (L 0) (L 1) * dist (L 1) (L 2) * dist (L 2) (L 3) * dist (L 3) (L 0)))
    (O : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (hO_mem : O ∈ convexHull ℝ S) (hr : 0 < r)
    (z u : ZMod 4 → ℂ) (s_l s_r : ZMod 4 → ℝ)
    (hz : ∀ k, z k = toC (L k - O))
    (hu_norm : ∀ k, ‖u k‖ = 1)
    (hz_ul : ∀ i, z i = ((r : ℂ) + Complex.I * (s_l i : ℂ)) * u i)
    (hz_ur : ∀ i, z (i + 1) = ((r : ℂ) + Complex.I * (s_r i : ℂ)) * u i)
    (hsl_ne0 : ∀ i, s_l i ≠ 0) (_hsr_ne0 : ∀ i, s_r i ≠ 0)
    (hsl_sr_neg : ∀ i : ZMod 4, s_l i * s_r i < 0)
    (hside_re : ∀ j, (z j * star (u j)).re = r ∧ (z (j + 1) * star (u j)).re = r)
    (hside_lt : ∀ j k, k ≠ j → k ≠ j + 1 → (z k * star (u j)).re < r)
    (hhalf_plane : ∀ j k, (z k * star (u j)).re ≤ r)
    (hnoncol_012 : ((z 1 - z 0) * star (z 2 - z 0)).im ≠ 0) :
    Cospherical S := by
  have hzmod_ne1 : ∀ i : ZMod 4, i ≠ i + 1 := by decide
  have hzmod_ne2 : ∀ i : ZMod 4, i ≠ i + 2 := by decide
  have hzmod_ne3 : ∀ i : ZMod 4, i ≠ i + 3 := by decide
  have h1 : ∀ k, z k = toC (L k - O) := hz
  have hz_sq_gt : ∀ k : ZMod 4, r ^ 2 < ‖z k‖ ^ 2 := by
    intro k
    have hnorm : ‖z k‖ ^ 2 = r ^ 2 + (s_l k) ^ 2 := by
      rw [hz_ul k, norm_mul, hu_norm k, mul_one, Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    linarith [sq_pos_iff.mpr (hsl_ne0 k)]
  let d : ZMod 4 → ℝ := fun k => Real.sqrt (‖z k‖ ^ 2 - r ^ 2)
  have hd_pos : ∀ k : ZMod 4, 0 < d k := fun k => Real.sqrt_pos.mpr (sub_pos.mpr (hz_sq_gt k))
  have hsl_sq : ∀ i : ZMod 4, (s_l i) ^ 2 = (d i) ^ 2 := by
    intro i
    have hnorm : ‖z i‖ ^ 2 = r ^ 2 + (s_l i) ^ 2 := by
      rw [hz_ul i, norm_mul, hu_norm i, mul_one, Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    rw [Real.sq_sqrt (sub_pos.mpr (hz_sq_gt i)).le]; linarith
  have hsr_sq : ∀ i : ZMod 4, (s_r i) ^ 2 = (d (i + 1)) ^ 2 := by
    intro i
    have hnorm : ‖z (i + 1)‖ ^ 2 = r ^ 2 + (s_r i) ^ 2 := by
      rw [hz_ur i, norm_mul, hu_norm i, mul_one, Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    rw [Real.sq_sqrt (sub_pos.mpr (hz_sq_gt (i + 1))).le]; linarith
  -- Constant sign ε ∈ {1, -1}
  let ε : ZMod 4 → ℝ := fun i => if 0 < s_r i then 1 else -1
  have hε_sq : ∀ i : ZMod 4, ε i ^ 2 = 1 := fun i => by dsimp [ε]; split_ifs <;> norm_num
  have hsr_eq : ∀ i : ZMod 4, s_r i = ε i * d (i + 1) := by
    intro i
    dsimp [ε]
    split_ifs with h
    · rw [one_mul]; exact (sq_eq_sq₀ h.le (hd_pos (i + 1)).le).mp (hsr_sq i)
    · rw [neg_one_mul, ← neg_eq_iff_eq_neg]
      have hneg : 0 ≤ -s_r i := by linarith
      exact (sq_eq_sq₀ hneg (hd_pos (i + 1)).le).mp (by rw [neg_sq]; exact hsr_sq i)
  have hsl_eq : ∀ i : ZMod 4, s_l i = -(ε i * d i) := by
    intro i
    have hprod := hsl_sr_neg i
    rw [hsr_eq i] at hprod
    have hsq : (s_l i) ^ 2 = (d i) ^ 2 := hsl_sq i
    dsimp [ε] at hprod ⊢
    split_ifs with h
    · simp only [if_pos h, one_mul] at hprod
      have hs_neg : s_l i < 0 := by nlinarith [hd_pos (i + 1)]
      rw [one_mul, ← neg_eq_iff_eq_neg]
      exact (sq_eq_sq₀ (by linarith) (hd_pos i).le).mp (by rw [neg_sq]; exact hsq)
    · simp only [if_neg h, neg_one_mul] at hprod
      have hs_pos : 0 < s_l i := by nlinarith [hd_pos (i + 1)]
      rw [neg_one_mul, neg_neg]
      exact (sq_eq_sq₀ hs_pos.le (hd_pos i).le).mp hsq
  have hε_const : ∀ i : ZMod 4, ε i = ε 0 := by
    have hadj_ε : ∀ i : ZMod 4, ε i = ε (i - 1) := by
      intro i
      by_contra hne_ε
      have hε_opp : ε i = -ε (i - 1) := by
        dsimp [ε] at hne_ε ⊢; split_ifs at hne_ε ⊢ <;> first | contradiction | norm_num
      have hz_eq1 := hz_ul i
      have hz_eq2 := hz_ur (i - 1)
      rw [sub_add_cancel] at hz_eq2
      rw [hsr_eq (i - 1), sub_add_cancel] at hz_eq2
      rw [hsl_eq i, hε_opp, neg_mul, neg_neg] at hz_eq1
      have hcoef : (r : ℂ) + Complex.I * (ε (i - 1) * d i) ≠ 0 := by
        intro h0
        have hre0 := congr_arg Complex.re h0
        simp at hre0; linarith
      have hu_eq : u i = u (i - 1) := by
        have hL : (r + Complex.I * (ε (i - 1) * d i : ℂ)) * u i = z i := by
          rw [hz_eq1]; push_cast; ring
        have hR : (r + Complex.I * (ε (i - 1) * d i : ℂ)) * u (i - 1) = z i := by
          rw [hz_eq2]; push_cast; ring
        exact mul_left_cancel₀ hcoef (hL.trans hR.symm)
      have hre_lt : (z (i - 1) * star (u i)).re < r :=
        hside_lt i (i - 1)
          (by rw [show i - 1 = i + 3 by rw [sub_eq_add_neg, show (-1 : ZMod 4) = 3 by decide]]; exact (hzmod_ne3 i).symm)
          (by rw [show i - 1 = i + 3 by rw [sub_eq_add_neg, show (-1 : ZMod 4) = 3 by decide],
            show i + 3 = (i + 1) + 2 by ring]; exact (hzmod_ne2 (i + 1)).symm)
      have hre_eq : (z (i - 1) * star (u (i - 1))).re = r := (hside_re (i - 1)).1
      rw [← hu_eq] at hre_eq
      linarith
    intro i
    fin_cases i
    · rfl
    · exact hadj_ε 1
    · exact (hadj_ε 2).trans (hadj_ε 1)
    · exact (hadj_ε 3).trans ((hadj_ε 2).trans (hadj_ε 1))
  let ε₀ : ℝ := ε 0
  have hε₀_sq : ε₀ ^ 2 = 1 := hε_sq 0
  have hsl_const : ∀ i : ZMod 4, s_l i = -(ε₀ * d i) := fun i => by rw [hsl_eq i, hε_const i]
  have hsr_const : ∀ i : ZMod 4, s_r i = ε₀ * d (i + 1) := fun i => by rw [hsr_eq i, hε_const i]
  -- Side lengths: dist (L i) (L (i + 1)) = d i + d (i + 1)
  have hside_len : ∀ i : ZMod 4, dist (L i) (L (i + 1)) = d i + d (i + 1) := by
    intro i
    rw [dist_eq_norm, norm_sub_rev, show L (i + 1) - L i = (L (i + 1) - O) - (L i - O) by abel,
      ← toC_norm, toC_sub]
    rw [← hz (i + 1), ← hz i]
    rw [hz_ur i, hz_ul i, hsr_const i, hsl_const i, ← sub_mul, norm_mul, hu_norm i, mul_one]
    have hdiff : ((r : ℂ) + Complex.I * ((ε₀ * d (i + 1) : ℝ) : ℂ)) -
        ((r : ℂ) + Complex.I * (-(ε₀ * d i) : ℝ)) =
        Complex.I * ((ε₀ * (d i + d (i + 1)) : ℝ) : ℂ) := by push_cast; ring
    rw [hdiff, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos (add_pos (hd_pos i) (hd_pos (i + 1)))]
    have habs : |ε₀| = 1 := by rw [← sq_eq_sq₀ (abs_nonneg ε₀) zero_le_one, one_pow, sq_abs]; exact hε₀_sq
    rw [habs, one_mul]
  -- Im(z i * star (z (i + 1))) = -ε₀ * r * (d i + d (i + 1))
  have hz_adj_im : ∀ i : ZMod 4, (z i * star (z (i + 1))).im = -ε₀ * r * (d i + d (i + 1)) := by
    intro i
    rw [hz_ul i, hz_ur i, hsl_const i, hsr_const i]
    have hu1 : u i * star (u i) = 1 := by
      rw [Complex.star_def, Complex.mul_conj, ← Complex.sq_norm, hu_norm i]; norm_num
    have hprod : ((r : ℂ) + Complex.I * (-(ε₀ * d i) : ℝ)) * u i *
        star (((r : ℂ) + Complex.I * ((ε₀ * d (i + 1) : ℝ) : ℂ)) * u i) =
        ((r : ℂ) - Complex.I * ((ε₀ * d i : ℝ) : ℂ)) * ((r : ℂ) - Complex.I * ((ε₀ * d (i + 1) : ℝ) : ℂ)) := by
      simp only [star_mul, star_add, Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
      calc _
          = ((r : ℂ) - Complex.I * ((ε₀ * d i : ℝ) : ℂ)) *
              ((r : ℂ) - Complex.I * ((ε₀ * d (i + 1) : ℝ) : ℂ)) * (u i * star (u i)) := by
            rw [Complex.star_def]; push_cast; ring
        _ = ((r : ℂ) - Complex.I * ((ε₀ * d i : ℝ) : ℂ)) *
              ((r : ℂ) - Complex.I * ((ε₀ * d (i + 1) : ℝ) : ℂ)) := by
            rw [hu1, mul_one]
    rw [hprod]
    simp [Complex.mul_im]
    ring
  -- Partition convexHull ℝ S into 4 triangles around O
  have hcov : convexHull ℝ S = ⋃ i : ZMod 4, convexHull ℝ ({O, L i, L (i + 1)} : Set (EuclideanSpace ℝ (Fin 2))) :=
    unit78_hcov L S S_def O r hO_mem hr z u d ε₀ hz hd_pos hε₀_sq hz_adj_im hside_re hhalf_plane
  have hvol_sum : (MeasureTheory.volume (convexHull ℝ S)).toReal =
      ∑ i : ZMod 4, (MeasureTheory.volume (convexHull ℝ ({O, L i, L (i + 1)} : Set (EuclideanSpace ℝ (Fin 2))))).toReal := by
    let T : ZMod 4 → Set (EuclideanSpace ℝ (Fin 2)) :=
      fun i => convexHull ℝ ({O, L i, L (i + 1)} : Set (EuclideanSpace ℝ (Fin 2)))
    have hT_meas : ∀ i, MeasurableSet (T i) := fun i =>
      ((Set.toFinite ({O, L i, L (i + 1)} : Set (EuclideanSpace ℝ (Fin 2)))).isCompact_convexHull (𝕜 := ℝ)).measurableSet
    have hT_fin : ∀ i, MeasureTheory.volume (T i) ≠ ⊤ := fun i =>
      ((Set.toFinite ({O, L i, L (i + 1)} : Set (EuclideanSpace ℝ (Fin 2)))).isCompact_convexHull (𝕜 := ℝ)).measure_lt_top.ne
    have hT_inter : ∀ i j : ZMod 4, i ≠ j → MeasureTheory.volume (T i ∩ T j) = 0 := by
      -- For each i ≠ j, T i ∩ T j is contained in the union of the 4 lines O L k (in fact just 1 line, or even simpler:
      -- any point y ∈ T i ∩ T j satisfies y - O = a_i (L_i - O) + b_i (L_{i+1} - O) = a_j (L_j - O) + b_j (L_{j+1} - O)
      -- Since T i and T j only share O or a ray O L_k, T i ∩ T j ⊆ ⋃ k, line O L_k!)
      intro i j hij
      have hsub : T i ∩ T j ⊆ ⋃ k : ZMod 4, (AffineSubspace.mk' O (Submodule.span ℝ {L k - O}) : Set (EuclideanSpace ℝ (Fin 2))) := by
        intro y ⟨hyi, hyj⟩
        by_contra hy_nmem
        have h_extract : ∀ k : ZMod 4, y ∈ T k →
            ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
              let p := (a / (a + b)) • L k + (b / (a + b)) • L (k + 1)
              y - O = (a + b) • (p - O) ∧ (toC (p - O) * star (u k)).re = r := by
          intro k hyk
          have hT_sub : T k ⊆ {x | ∃ c0 a b : ℝ, 0 ≤ c0 ∧ 0 ≤ a ∧ 0 ≤ b ∧ c0 + a + b = 1 ∧
              x = c0 • O + a • L k + b • L (k + 1)} := by
            refine convexHull_min ?_ ?_
            · rintro x (rfl | rfl | rfl)
              · exact ⟨1, 0, 0, zero_le_one, le_rfl, le_rfl, by norm_num, by simp⟩
              · exact ⟨0, 1, 0, le_rfl, zero_le_one, le_rfl, by norm_num, by simp⟩
              · exact ⟨0, 0, 1, le_rfl, le_rfl, zero_le_one, by norm_num, by simp⟩
            · rintro x1 ⟨c0, a, b, hc0, ha, hb, hsum, rfl⟩ x2 ⟨c0', a', b', hc0', ha', hb', hsum', rfl⟩ s t hs ht hst
              refine ⟨s * c0 + t * c0', s * a + t * a', s * b + t * b',
                add_nonneg (mul_nonneg hs hc0) (mul_nonneg ht hc0'),
                add_nonneg (mul_nonneg hs ha) (mul_nonneg ht ha'),
                add_nonneg (mul_nonneg hs hb) (mul_nonneg ht hb'),
                by linear_combination s * hsum + t * hsum' + hst, ?_⟩
              module
          rcases hT_sub hyk with ⟨c0, a, b, hc0, ha, hb, hsum, hy_eq⟩
          have ha_pos : 0 < a := by
            refine lt_of_le_of_ne ha (fun ha0 => ?_)
            apply hy_nmem
            refine Set.mem_iUnion.mpr ⟨k + 1, ?_⟩
            rw [SetLike.mem_coe, AffineSubspace.mem_mk', Submodule.mem_span_singleton]
            refine ⟨b, ?_⟩
            rw [hy_eq, ← ha0, zero_smul, add_zero, show c0 = 1 - b by linarith, vsub_eq_sub]
            module
          have hb_pos : 0 < b := by
            refine lt_of_le_of_ne hb (fun hb0 => ?_)
            apply hy_nmem
            refine Set.mem_iUnion.mpr ⟨k, ?_⟩
            rw [SetLike.mem_coe, AffineSubspace.mem_mk', Submodule.mem_span_singleton]
            refine ⟨a, ?_⟩
            rw [hy_eq, ← hb0, zero_smul, add_zero, show c0 = 1 - a by linarith, vsub_eq_sub]
            module
          have hab_pos : 0 < a + b := add_pos ha_pos hb_pos
          refine ⟨a, b, ha_pos, hb_pos, ?_, ?_⟩
          · rw [hy_eq]
            have hc0_eq : c0 = 1 - a - b := by linarith
            rw [hc0_eq]
            rw [smul_sub, smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hab_pos.ne',
              mul_div_cancel₀ _ hab_pos.ne']
            module
          · have hsub_p : (a / (a + b)) • L k + (b / (a + b)) • L (k + 1) - O =
                (a / (a + b)) • (L k - O) + (b / (a + b)) • (L (k + 1) - O) := by
              have : (a / (a + b)) + (b / (a + b)) = 1 := by field_simp [hab_pos.ne']
              calc (a / (a + b)) • L k + (b / (a + b)) • L (k + 1) - O
                  = (a / (a + b)) • L k + (b / (a + b)) • L (k + 1) -
                    ((a / (a + b)) + (b / (a + b))) • O := by rw [this, one_smul]
                _ = _ := by module
            rw [hsub_p, toC_add, toC_smul, toC_smul, add_mul, mul_assoc, mul_assoc,
              Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
            rw [← hz k, ← hz (k + 1)]
            rw [(hside_re k).1, (hside_re k).2]
            field_simp [hab_pos.ne']
        rcases h_extract i hyi with ⟨ai, bi, hai, hbi, hpi_eq, hpi_re⟩
        rcases h_extract j hyj with ⟨aj, bj, haj, hbj, hpj_eq, hpj_re⟩
        dsimp at hpi_eq hpi_re hpj_eq hpj_re
        set pi := (ai / (ai + bi)) • L i + (bi / (ai + bi)) • L (i + 1)
        set pj := (aj / (aj + bj)) • L j + (bj / (aj + bj)) • L (j + 1)
        have h_cross : ∀ m n : ZMod 4, m ≠ n → ∀ am bm : ℝ, 0 < am → 0 < bm →
            (toC (((am / (am + bm)) • L m + (bm / (am + bm)) • L (m + 1)) - O) * star (u n)).re < r := by
          intro m n hmn am bm ham hbm
          have habm : 0 < am + bm := add_pos ham hbm
          have hsub_m : (am / (am + bm)) • L m + (bm / (am + bm)) • L (m + 1) - O =
              (am / (am + bm)) • (L m - O) + (bm / (am + bm)) • (L (m + 1) - O) := by
            have : am / (am + bm) + bm / (am + bm) = 1 := by field_simp [habm.ne']
            calc (am / (am + bm)) • L m + (bm / (am + bm)) • L (m + 1) - O
                = (am / (am + bm)) • L m + (bm / (am + bm)) • L (m + 1) -
                  (am / (am + bm) + bm / (am + bm)) • O := by rw [this, one_smul]
              _ = _ := by module
          rw [hsub_m, toC_add, toC_smul, toC_smul, add_mul, mul_assoc, mul_assoc,
            Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
          rw [← hz m, ← hz (m + 1)]
          have h1 : (z m * star (u n)).re ≤ r := hhalf_plane n m
          have h2 : (z (m + 1) * star (u n)).re ≤ r := hhalf_plane n (m + 1)
          have hw1 : 0 < am / (am + bm) := div_pos ham habm
          have hw2 : 0 < bm / (am + bm) := div_pos hbm habm
          have hwsum : am / (am + bm) + bm / (am + bm) = 1 := by field_simp [habm.ne']
          by_cases hm_eq : m = n + 1
          · have hm1_ne1 : m + 1 ≠ n := by rw [hm_eq, add_assoc, show (1 + 1 : ZMod 4) = 2 by decide]; exact (hzmod_ne2 n).symm
            have hm1_ne2 : m + 1 ≠ n + 1 := by rw [hm_eq]; exact (hzmod_ne1 (n + 1)).symm
            have hlt2 := hside_lt n (m + 1) hm1_ne1 hm1_ne2
            nlinarith
          · have hlt1 := hside_lt n m hmn hm_eq
            nlinarith
        have hpj_lt : (toC (pj - O) * star (u i)).re < r := h_cross j i hij.symm aj bj haj hbj
        have hpi_lt : (toC (pi - O) * star (u j)).re < r := h_cross i j hij ai bi hai hbi
        have hab_i : 0 < ai + bi := add_pos hai hbi
        have hab_j : 0 < aj + bj := add_pos haj hbj
        rcases le_or_gt (aj + bj) (ai + bi) with hle | hgt
        · have hrel : pi - O = ((aj + bj) / (ai + bi)) • (pj - O) := by
            have h1 : (ai + bi) • (pi - O) = (aj + bj) • (pj - O) := by rw [← hpi_eq, ← hpj_eq]
            calc pi - O = (ai + bi)⁻¹ • ((ai + bi) • (pi - O)) := by
                  rw [smul_smul, inv_mul_cancel₀ hab_i.ne', one_smul]
              _ = (ai + bi)⁻¹ • ((aj + bj) • (pj - O)) := by rw [h1]
              _ = ((aj + bj) / (ai + bi)) • (pj - O) := by rw [smul_smul, div_eq_inv_mul]
          have hre_rel : (toC (pi - O) * star (u i)).re = ((aj + bj) / (ai + bi)) * (toC (pj - O) * star (u i)).re := by
            rw [hrel, toC_smul, mul_assoc, Complex.re_ofReal_mul]
          have hle1 : (aj + bj) / (ai + bi) ≤ 1 := (div_le_one hab_i).mpr hle
          have hpos : 0 < (aj + bj) / (ai + bi) := div_pos hab_j hab_i
          rw [← Complex.star_def] at hpi_re
          nlinarith [mul_nonneg (sub_nonneg.mpr hle1) hr.le, mul_pos hpos (sub_pos.mpr hpj_lt)]
        · have hrel : pj - O = ((ai + bi) / (aj + bj)) • (pi - O) := by
            have h1 : (aj + bj) • (pj - O) = (ai + bi) • (pi - O) := by rw [← hpi_eq, ← hpj_eq]
            calc pj - O = (aj + bj)⁻¹ • ((aj + bj) • (pj - O)) := by
                  rw [smul_smul, inv_mul_cancel₀ hab_j.ne', one_smul]
              _ = (aj + bj)⁻¹ • ((ai + bi) • (pi - O)) := by rw [h1]
              _ = ((ai + bi) / (aj + bj)) • (pi - O) := by rw [smul_smul, div_eq_inv_mul]
          have hre_rel : (toC (pj - O) * star (u j)).re = ((ai + bi) / (aj + bj)) * (toC (pi - O) * star (u j)).re := by
            rw [hrel, toC_smul, mul_assoc, Complex.re_ofReal_mul]
          have hle1 : (ai + bi) / (aj + bj) ≤ 1 := (div_le_one hab_j).mpr hgt.le
          have hpos : 0 < (ai + bi) / (aj + bj) := div_pos hab_i hab_j
          rw [← Complex.star_def] at hpj_re
          nlinarith [mul_nonneg (sub_nonneg.mpr hle1) hr.le, mul_pos hpos (sub_pos.mpr hpi_lt)]
      refine MeasureTheory.measure_mono_null hsub (MeasureTheory.measure_iUnion_null_iff.mpr fun k => ?_)
      have hne_top : AffineSubspace.mk' O (Submodule.span ℝ {L k - O}) ≠ ⊤ := by
        intro htop
        have hz0 : z k ≠ 0 := by
          intro h0; have : ‖z k‖ ^ 2 = 0 := by rw [h0, norm_zero, zero_pow two_ne_zero]
          linarith [hz_sq_gt k, sq_nonneg r]
        let perp_pt : EuclideanSpace ℝ (Fin 2) := O + !₂[-(L k - O) 1, (L k - O) 0]
        have hmem : perp_pt ∈ (AffineSubspace.mk' O (Submodule.span ℝ {L k - O}) : Set (EuclideanSpace ℝ (Fin 2))) := by
          rw [htop]; trivial
        rw [SetLike.mem_coe, AffineSubspace.mem_mk', Submodule.mem_span_singleton] at hmem
        rcases hmem with ⟨c, hc⟩
        have h0 := congr_fun (congr_arg WithLp.ofLp hc) 0
        have h1 := congr_fun (congr_arg WithLp.ofLp hc) 1
        simp [perp_pt] at h0 h1
        have hc_pos : 0 < c ^ 2 + 1 := by positivity
        have hcx : (c ^ 2 + 1) * ((L k).ofLp 0 - O.ofLp 0) = 0 := by linear_combination c * h0 - h1
        have hcy : (c ^ 2 + 1) * ((L k).ofLp 1 - O.ofLp 1) = 0 := by linear_combination c * h1 + h0
        have hsub0 : (L k - O) 0 = 0 := (mul_eq_zero.mp hcx).resolve_left hc_pos.ne'
        have hsub1 : (L k - O) 1 = 0 := (mul_eq_zero.mp hcy).resolve_left hc_pos.ne'
        apply hz0
        rw [hz k]
        apply Complex.ext
        · simp only [toC, Complex.zero_re]; exact hsub0
        · simp only [toC, Complex.zero_im]; exact hsub1
      exact MeasureTheory.Measure.addHaar_affineSubspace MeasureTheory.volume _ hne_top
    rw [hcov]
    -- Use measure_biUnion_finset₀
    have hvol_eq : MeasureTheory.volume (⋃ i ∈ (Finset.univ : Finset (ZMod 4)), T i) =
        ∑ i ∈ (Finset.univ : Finset (ZMod 4)), MeasureTheory.volume (T i) :=
      MeasureTheory.measure_biUnion_finset₀
        (fun i _ j _ hij => hT_inter i j hij) (fun i _ => (hT_meas i).nullMeasurableSet)
    rw [show (⋃ i : ZMod 4, T i) = ⋃ i ∈ (Finset.univ : Finset (ZMod 4)), T i by simp, hvol_eq]
    exact ENNReal.toReal_sum (fun i _ => hT_fin i)
  have hvol_tri : ∀ i : ZMod 4,
      (MeasureTheory.volume (convexHull ℝ ({O, L i, L (i + 1)} : Set (EuclideanSpace ℝ (Fin 2))))).toReal =
      r * (d i + d (i + 1)) / 2 := by
    intro i
    rw [volume_triangle, ← hz i, ← hz (i + 1), hz_adj_im i, abs_mul, abs_mul, abs_neg,
      show |ε₀| = 1 by rw [← sq_eq_sq₀ (abs_nonneg ε₀) zero_le_one, one_pow, sq_abs]; exact hε₀_sq,
      one_mul, abs_of_pos hr, abs_of_pos (add_pos (hd_pos i) (hd_pos (i + 1)))]
  have hvol_d : (MeasureTheory.volume (convexHull ℝ S)).toReal = r * (d 0 + d 1 + d 2 + d 3) := by
    rw [hvol_sum]
    simp_rw [hvol_tri]
    rw [show (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} by decide]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    rw [show (0 + 1 : ZMod 4) = 1 by decide, show (1 + 1 : ZMod 4) = 2 by decide,
      show (2 + 1 : ZMod 4) = 3 by decide, show (3 + 1 : ZMod 4) = 0 by decide]
    ring
  have harea_sq : r ^ 2 * (d 0 + d 1 + d 2 + d 3) ^ 2 =
      (d 0 + d 1) * (d 1 + d 2) * (d 2 + d 3) * (d 3 + d 0) := by
    have h1 : (MeasureTheory.volume (convexHull ℝ S)).toReal ^ 2 =
        dist (L 0) (L 1) * dist (L 1) (L 2) * dist (L 2) (L 3) * dist (L 3) (L 0) := by
      rw [harea, Real.sq_sqrt (mul_nonneg (mul_nonneg (mul_nonneg dist_nonneg dist_nonneg) dist_nonneg) dist_nonneg)]
    have hs0 := hside_len 0
    have hs1 := hside_len 1
    have hs2 := hside_len 2
    have hs3 := hside_len 3
    rw [show (0 + 1 : ZMod 4) = 1 by decide] at hs0
    rw [show (1 + 1 : ZMod 4) = 2 by decide] at hs1
    rw [show (2 + 1 : ZMod 4) = 3 by decide] at hs2
    rw [show (3 + 1 : ZMod 4) = 0 by decide] at hs3
    rw [hvol_d, hs0, hs1, hs2, hs3] at h1
    linarith
  have hu_step : ∀ k : ZMod 4,
      ((r : ℂ) + Complex.I * ((ε₀ * d (k + 1) : ℝ) : ℂ)) * u k =
      ((r : ℂ) - Complex.I * ((ε₀ * d (k + 1) : ℝ) : ℂ)) * u (k + 1) := by
    intro k
    have h1 := hz_ur k
    have h2 := hz_ul (k + 1)
    rw [hsr_const k] at h1
    rw [hsl_const (k + 1)] at h2
    calc ((r : ℂ) + Complex.I * ((ε₀ * d (k + 1) : ℝ) : ℂ)) * u k
        = z (k + 1) := by rw [← h1]
      _ = ((r : ℂ) - Complex.I * ((ε₀ * d (k + 1) : ℝ) : ℂ)) * u (k + 1) := by
          rw [h2]; push_cast; ring
  have hprod_eq :
      ((r : ℂ) + Complex.I * ((ε₀ * d 1 : ℝ) : ℂ)) *
      ((r : ℂ) + Complex.I * ((ε₀ * d 2 : ℝ) : ℂ)) *
      ((r : ℂ) + Complex.I * ((ε₀ * d 3 : ℝ) : ℂ)) *
      ((r : ℂ) + Complex.I * ((ε₀ * d 0 : ℝ) : ℂ)) =
      ((r : ℂ) - Complex.I * ((ε₀ * d 1 : ℝ) : ℂ)) *
      ((r : ℂ) - Complex.I * ((ε₀ * d 2 : ℝ) : ℂ)) *
      ((r : ℂ) - Complex.I * ((ε₀ * d 3 : ℝ) : ℂ)) *
      ((r : ℂ) - Complex.I * ((ε₀ * d 0 : ℝ) : ℂ)) := by
    have h0 := hu_step 0
    have h1 := hu_step 1
    have h2 := hu_step 2
    have h3 := hu_step 3
    rw [show (0 + 1 : ZMod 4) = 1 by decide] at h0
    rw [show (1 + 1 : ZMod 4) = 2 by decide] at h1
    rw [show (2 + 1 : ZMod 4) = 3 by decide] at h2
    rw [show (3 + 1 : ZMod 4) = 0 by decide] at h3
    have hu_ne : ∀ k : ZMod 4, u k ≠ 0 := fun k hk => by
      have := hu_norm k; rw [hk, norm_zero] at this; norm_num at this
    have hu_prod_ne : u 0 * u 1 * u 2 * u 3 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (hu_ne 0) (hu_ne 1)) (hu_ne 2)) (hu_ne 3)
    apply mul_right_cancel₀ hu_prod_ne
    calc _ = (((r : ℂ) + Complex.I * ((ε₀ * d 1 : ℝ) : ℂ)) * u 0) *
             (((r : ℂ) + Complex.I * ((ε₀ * d 2 : ℝ) : ℂ)) * u 1) *
             (((r : ℂ) + Complex.I * ((ε₀ * d 3 : ℝ) : ℂ)) * u 2) *
             (((r : ℂ) + Complex.I * ((ε₀ * d 0 : ℝ) : ℂ)) * u 3) := by ring
      _ = (((r : ℂ) - Complex.I * ((ε₀ * d 1 : ℝ) : ℂ)) * u 1) *
          (((r : ℂ) - Complex.I * ((ε₀ * d 2 : ℝ) : ℂ)) * u 2) *
          (((r : ℂ) - Complex.I * ((ε₀ * d 3 : ℝ) : ℂ)) * u 3) *
          (((r : ℂ) - Complex.I * ((ε₀ * d 0 : ℝ) : ℂ)) * u 0) := by
          rw [h0, h1, h2, h3]
      _ = _ := by ring
  have hcubic : r ^ 2 * (d 0 + d 1 + d 2 + d 3) =
      d 0 * d 1 * d 2 + d 1 * d 2 * d 3 + d 2 * d 3 * d 0 + d 3 * d 0 * d 1 := by
    have him := congr_arg Complex.im hprod_eq
    have him_lhs : (((r : ℂ) + Complex.I * ((ε₀ * d 1 : ℝ) : ℂ)) *
        ((r : ℂ) + Complex.I * ((ε₀ * d 2 : ℝ) : ℂ)) *
        ((r : ℂ) + Complex.I * ((ε₀ * d 3 : ℝ) : ℂ)) *
        ((r : ℂ) + Complex.I * ((ε₀ * d 0 : ℝ) : ℂ))).im =
        ε₀ * r ^ 3 * (d 0 + d 1 + d 2 + d 3) -
        ε₀ ^ 3 * r * (d 0 * d 1 * d 2 + d 1 * d 2 * d 3 + d 2 * d 3 * d 0 + d 3 * d 0 * d 1) := by
      simp [Complex.mul_im, Complex.mul_re]; ring
    have him_rhs : (((r : ℂ) - Complex.I * ((ε₀ * d 1 : ℝ) : ℂ)) *
        ((r : ℂ) - Complex.I * ((ε₀ * d 2 : ℝ) : ℂ)) *
        ((r : ℂ) - Complex.I * ((ε₀ * d 3 : ℝ) : ℂ)) *
        ((r : ℂ) - Complex.I * ((ε₀ * d 0 : ℝ) : ℂ))).im =
        -(ε₀ * r ^ 3 * (d 0 + d 1 + d 2 + d 3) -
        ε₀ ^ 3 * r * (d 0 * d 1 * d 2 + d 1 * d 2 * d 3 + d 2 * d 3 * d 0 + d 3 * d 0 * d 1)) := by
      simp [Complex.mul_im, Complex.mul_re]; ring
    rw [him_lhs, him_rhs] at him
    have hε₀_ne : ε₀ ≠ 0 := fun h => by rw [h] at hε₀_sq; norm_num at hε₀_sq
    have hεr : ε₀ * r ≠ 0 := mul_ne_zero hε₀_ne hr.ne'
    have hzero : (ε₀ * r) * (r ^ 2 * (d 0 + d 1 + d 2 + d 3) -
        (d 0 * d 1 * d 2 + d 1 * d 2 * d 3 + d 2 * d 3 * d 0 + d 3 * d 0 * d 1)) = 0 := by
      calc (ε₀ * r) * (r ^ 2 * (d 0 + d 1 + d 2 + d 3) -
              (d 0 * d 1 * d 2 + d 1 * d 2 * d 3 + d 2 * d 3 * d 0 + d 3 * d 0 * d 1))
          = ε₀ * r ^ 3 * (d 0 + d 1 + d 2 + d 3) -
            ε₀ * (ε₀ ^ 2) * r * (d 0 * d 1 * d 2 + d 1 * d 2 * d 3 + d 2 * d 3 * d 0 + d 3 * d 0 * d 1) := by
              rw [hε₀_sq]; ring
        _ = ε₀ * r ^ 3 * (d 0 + d 1 + d 2 + d 3) -
            ε₀ ^ 3 * r * (d 0 * d 1 * d 2 + d 1 * d 2 * d 3 + d 2 * d 3 * d 0 + d 3 * d 0 * d 1) := by ring
        _ = 0 := by linarith
    linarith [(mul_eq_zero.mp hzero).resolve_left hεr]
  have hd_opp : d 0 * d 2 = d 1 * d 3 := by
    have hsq0 : (d 0 * d 2 - d 1 * d 3) ^ 2 = 0 := by
      calc (d 0 * d 2 - d 1 * d 3) ^ 2
          = (d 0 + d 1) * (d 1 + d 2) * (d 2 + d 3) * (d 3 + d 0) -
            (d 0 + d 1 + d 2 + d 3) * (d 0 * d 1 * d 2 + d 1 * d 2 * d 3 + d 2 * d 3 * d 0 + d 3 * d 0 * d 1) := by
              ring
        _ = r ^ 2 * (d 0 + d 1 + d 2 + d 3) ^ 2 - (d 0 + d 1 + d 2 + d 3) * (r ^ 2 * (d 0 + d 1 + d 2 + d 3)) := by
              rw [harea_sq, hcubic]
        _ = 0 := by ring
    linarith [sq_eq_zero_iff.mp hsq0]
  have hr_opp : r ^ 2 = d 0 * d 2 := by
    have hsum_pos : 0 < d 0 + d 1 + d 2 + d 3 := add_pos (add_pos (add_pos (hd_pos 0) (hd_pos 1)) (hd_pos 2)) (hd_pos 3)
    have hmul : (r ^ 2 - d 0 * d 2) * (d 0 + d 1 + d 2 + d 3) = 0 := by
      calc (r ^ 2 - d 0 * d 2) * (d 0 + d 1 + d 2 + d 3)
          = r ^ 2 * (d 0 + d 1 + d 2 + d 3) - (d 0 * d 2 * (d 1 + d 3) + (d 0 * d 2) * (d 0 + d 2)) := by ring
        _ = (d 0 * d 1 * d 2 + d 1 * d 2 * d 3 + d 2 * d 3 * d 0 + d 3 * d 0 * d 1) -
            (d 0 * d 2 * (d 1 + d 3) + (d 1 * d 3) * (d 0 + d 2)) := by rw [hcubic, hd_opp]
        _ = 0 := by ring
    linarith [(mul_eq_zero.mp hmul).resolve_right hsum_pos.ne']
  have hcr_im : ((z 1 - z 3) * star (z 2 - z 3) * (z 2 - z 0) * star (z 1 - z 0)).im = 0 :=
    unit78_cross_ratio_im_zero r ε₀ hr hε₀_sq d hd_opp hr_opp z u hu_norm
      (fun i => by rw [hz_ul i, hsl_const i]) (fun i => by rw [hz_ur i, hsr_const i]) hu_step
  have hcos_C : Cospherical ({z 0, z 1, z 2, z 3} : Set ℂ) :=
    cospherical_of_cross_ratio_real hnoncol_012 hcr_im
  rcases hcos_C with ⟨C, R, hCR⟩
  let C_E : EuclideanSpace ℝ (Fin 2) := O + !₂[C.re, C.im]
  refine ⟨C_E, R, ?_⟩
  rw [S_def]
  rintro x ⟨k, rfl⟩
  have hzk : z k ∈ ({z 0, z 1, z 2, z 3} : Set ℂ) := by
    fin_cases k
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  have hdist_C : dist (z k) C = R := hCR (z k) hzk
  have htoC_CE : toC (C_E - O) = C := by
    apply Complex.ext <;> simp [C_E, toC]
  rw [← hdist_C, hz k, ← htoC_CE, toC_dist (L k - O) (C_E - O), dist_eq_norm, dist_eq_norm,
    show L k - O - (C_E - O) = L k - C_E by abel]

private lemma unit78_s_ne0 (L I : ZMod 4 → EuclideanSpace ℝ (Fin 2)) (O : EuclideanSpace ℝ (Fin 2))
    (r : ℝ) (hr : 0 < r) (z u : ZMod 4 → ℂ) (s_l s_r : ZMod 4 → ℝ)
    (hz : ∀ k, z k = toC (L k - O))
    (hu : ∀ k, u k = (1 / r : ℂ) * toC (I k - O))
    (hz_ul : ∀ i, z i = ((r : ℂ) + Complex.I * (s_l i : ℂ)) * u i)
    (hz_ur : ∀ i, z (i + 1) = ((r : ℂ) + Complex.I * (s_r i : ℂ)) * u i)
    (hI_dist : ∀ i, dist O (I i) = r)
    (hI_uniq : ∀ i J, Collinear ℝ ({J, L i, L (i + 1)} : Set (EuclideanSpace ℝ (Fin 2))) → dist O J = r → J = I i)
    (hperp : ∀ i, inner ℝ (I i - O) (L (i + 1) - L i) = 0)
    (hnoncol_im : ∀ i j k : ZMod 4, i ≠ j → j ≠ k → i ≠ k → ((z j - z i) * star (z k - z i)).im ≠ 0) :
    (∀ i : ZMod 4, s_l i ≠ 0) ∧ (∀ i : ZMod 4, s_r i ≠ 0) := by
  have hzmod_ne1 : ∀ i : ZMod 4, i ≠ i + 1 := by decide
  have hzmod_ne2 : ∀ i : ZMod 4, i ≠ i + 2 := by decide
  have hzmod_ne3 : ∀ i : ZMod 4, i ≠ i + 3 := by decide
  have hsl_ne0 : ∀ i : ZMod 4, s_l i ≠ 0 := by
    intro i hs0
    have hzI : toC (L i - O) = toC (I i - O) := by
      rw [← hz i]
      rw [hz_ul i, hs0]; simp only [Complex.ofReal_zero, mul_zero, add_zero]
      rw [hu i]; rw [← mul_assoc, show (r : ℂ) * (1 / r : ℂ) = 1 by field_simp [hr.ne'], one_mul]
    have hLI : L i = I i := by
      have : ‖L i - I i‖ = 0 := by
        rw [← toC_norm (L i - I i), show L i - I i = (L i - O) - (I i - O) by abel, toC_sub, hzI, sub_self, norm_zero]
      exact sub_eq_zero.mp (norm_eq_zero.mp this)
    have hIi1 : I (i - 1) = L i := by
      refine (hI_uniq (i - 1) (L i) ?_ (hLI ▸ hI_dist i)).symm
      rw [sub_add_cancel]
      exact (collinear_pair ℝ (L (i - 1)) (L i)).subset (by rintro x (rfl | rfl | rfl) <;> simp)
    have h1 : inner ℝ (L i - O) (L (i + 1) - L i) = 0 := hLI ▸ hperp i
    have h2 : inner ℝ (L i - O) (L i - L (i - 1)) = 0 := by
      have := hperp (i - 1)
      rw [sub_add_cancel, hIi1] at this
      exact this
    have him0 : ((z (i + 1) - z i) * star (z (i - 1) - z i)).im = 0 := by
      have hz0 : z i ≠ 0 := by
        intro h0
        have hnorm0 : ‖L i - O‖ = 0 := by rw [← toC_norm (L i - O), ← hz i]; rw [h0, norm_zero]
        have hdist0 : dist O (L i) = 0 := by rw [_root_.dist_comm, dist_eq_norm, hnorm0]
        linarith [hLI ▸ hI_dist i]
      have h1c : ((z (i + 1) - z i) * star (z i)).re = 0 := by
        simp only [hz]
        rw [← toC_sub, show (L (i + 1) - O) - (L i - O) = L (i + 1) - L i by abel,
          toC_re_mul_conj, real_inner_comm]
        exact h1
      have h2c : ((z (i - 1) - z i) * star (z i)).re = 0 := by
        simp only [hz]
        rw [← toC_sub, show (L (i - 1) - O) - (L i - O) = -(L i - L (i - 1)) by abel,
          toC_re_mul_conj, inner_neg_left, real_inner_comm, h2, neg_zero]
      exact im_eq_zero_of_re_mul_conj_eq_zero hz0 h1c h2c
    exact hnoncol_im i (i + 1) (i - 1) (hzmod_ne1 i)
      (by rw [show i + 1 = (i - 1) + 2 by ring]; exact (hzmod_ne2 (i - 1)).symm)
      (by rw [show i - 1 = i + 3 by rw [sub_eq_add_neg, show (-1 : ZMod 4) = 3 by decide]]; exact hzmod_ne3 i) him0
  have hsr_ne0 : ∀ i : ZMod 4, s_r i ≠ 0 := by
    intro i hs0
    have hzI : toC (L (i + 1) - O) = toC (I i - O) := by
      rw [← hz (i + 1)]
      rw [hz_ur i, hs0]; simp only [Complex.ofReal_zero, mul_zero, add_zero]
      rw [hu i]; rw [← mul_assoc, show (r : ℂ) * (1 / r : ℂ) = 1 by field_simp [hr.ne'], one_mul]
    have hLI : L (i + 1) = I i := by
      have : ‖L (i + 1) - I i‖ = 0 := by
        rw [← toC_norm (L (i + 1) - I i), show L (i + 1) - I i = (L (i + 1) - O) - (I i - O) by abel, toC_sub, hzI, sub_self, norm_zero]
      exact sub_eq_zero.mp (norm_eq_zero.mp this)
    have hIi1 : I (i + 1) = L (i + 1) := by
      refine (hI_uniq (i + 1) (L (i + 1)) ?_ (hLI ▸ hI_dist i)).symm
      exact (collinear_pair ℝ (L (i + 1)) (L (i + 1 + 1))).subset (by rintro x (rfl | rfl | rfl) <;> simp)
    have h1 : inner ℝ (L (i + 1) - O) (L (i + 1) - L i) = 0 := hLI ▸ hperp i
    have h2 : inner ℝ (L (i + 1) - O) (L (i + 1 + 1) - L (i + 1)) = 0 := hIi1 ▸ hperp (i + 1)
    have him0 : ((z (i + 1 + 1) - z (i + 1)) * star (z i - z (i + 1))).im = 0 := by
      have hz0 : z (i + 1) ≠ 0 := by
        intro h0
        have hnorm0 : ‖L (i + 1) - O‖ = 0 := by rw [← toC_norm (L (i + 1) - O), ← hz (i + 1)]; rw [h0, norm_zero]
        have hdist0 : dist O (L (i + 1)) = 0 := by rw [_root_.dist_comm, dist_eq_norm, hnorm0]
        linarith [hLI ▸ hI_dist i]
      have h1c : ((z (i + 1 + 1) - z (i + 1)) * star (z (i + 1))).re = 0 := by
        simp only [hz]
        rw [← toC_sub, show (L (i + 1 + 1) - O) - (L (i + 1) - O) = L (i + 1 + 1) - L (i + 1) by abel,
          toC_re_mul_conj, real_inner_comm]
        exact h2
      have h2c : ((z i - z (i + 1)) * star (z (i + 1))).re = 0 := by
        simp only [hz]
        rw [← toC_sub, show (L i - O) - (L (i + 1) - O) = -(L (i + 1) - L i) by abel,
          toC_re_mul_conj, inner_neg_left, real_inner_comm, h1, neg_zero]
      exact im_eq_zero_of_re_mul_conj_eq_zero hz0 h1c h2c
    exact hnoncol_im (i + 1) (i + 1 + 1) i (hzmod_ne1 (i + 1))
      (by rw [add_assoc, show (1 + 1 : ZMod 4) = 2 by decide]; exact (hzmod_ne2 i).symm)
      (hzmod_ne1 i).symm him0
  exact ⟨hsl_ne0, hsr_ne0⟩

/-- Unit 78: PutnamBench.putnam_1970_b6 (Putnam 1970 B6). Prove exactly this statement; do not change it. -/
theorem proof (L : ZMod 4 → (EuclideanSpace ℝ (Fin 2)))
(S : Set (EuclideanSpace ℝ (Fin 2)))
(S_def : S = {L i | i : ZMod 4})
(hSquad : S.ncard = 4 ∧ ∀ s ⊆ S, s.ncard = 3 → ¬ Collinear ℝ s)
(hlens : dist (L 0) (L 1) > 0 ∧ dist (L 1) (L 2) > 0 ∧ dist (L 2) (L 3) > 0 ∧ dist (L 3) (L 0) > 0)
(horder : ∀ i : ZMod 4, segment ℝ (L i) (L (i + 1)) ∩ interior (convexHull ℝ S) = ∅)
(hcircum : ∃ (O: EuclideanSpace ℝ (Fin 2)) (r : ℝ), O ∈ convexHull ℝ S ∧ r > 0 ∧ ∀ i : ZMod 4,
∃! I : EuclideanSpace ℝ (Fin 2), Collinear ℝ {I, L i, L (i + 1)} ∧ dist O I = r)
(harea : (MeasureTheory.volume (convexHull ℝ S)).toReal =
Real.sqrt (dist (L 0) (L 1) * dist (L 1) (L 2) * dist (L 2) (L 3) * dist (L 3) (L 0)))
: Cospherical S := by
  rcases hcircum with ⟨O, r, hO_mem, hr, htan⟩
  have hI_ex : ∀ i : ZMod 4, ∃ I : EuclideanSpace ℝ (Fin 2),
      Collinear ℝ ({I, L i, L (i + 1)} : Set (EuclideanSpace ℝ (Fin 2))) ∧ dist O I = r ∧
      ∀ J, Collinear ℝ ({J, L i, L (i + 1)} : Set (EuclideanSpace ℝ (Fin 2))) → dist O J = r → J = I := by
    intro i
    obtain ⟨I, ⟨h1, h2⟩, h3⟩ := htan i
    exact ⟨I, h1, h2, fun J hJ1 hJ2 => h3 J ⟨hJ1, hJ2⟩⟩
  choose I hI_col hI_dist hI_uniq using hI_ex
  have hne_adj : ∀ i : ZMod 4, L i ≠ L (i + 1) := by
    intro i h
    have hd : dist (L i) (L (i + 1)) = 0 := by rw [h, _root_.dist_self]
    fin_cases i
    · exact absurd (hd : dist (L 0) (L 1) = 0) hlens.1.ne'
    · exact absurd (hd : dist (L 1) (L 2) = 0) hlens.2.1.ne'
    · exact absurd (hd : dist (L 2) (L 3) = 0) hlens.2.2.1.ne'
    · exact absurd (hd : dist (L 3) (L 0) = 0) hlens.2.2.2.ne'
  have hL_inj : Function.Injective L := by
    intro i j hij
    by_contra hne
    have hS_sub : S ⊆ ((Finset.univ.erase j : Finset (ZMod 4)).image L : Set (EuclideanSpace ℝ (Fin 2))) := by
      rw [S_def]
      rintro _ ⟨k, rfl⟩
      simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
      by_cases hkj : k = j
      · exact ⟨i, hne, hkj ▸ hij⟩
      · exact ⟨k, hkj, rfl⟩
    have hcard : S.ncard ≤ 3 := by
      calc S.ncard ≤ (((Finset.univ.erase j : Finset (ZMod 4)).image L : Finset (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))).ncard :=
            Set.ncard_le_ncard hS_sub (Finset.finite_toSet _)
        _ = ((Finset.univ.erase j : Finset (ZMod 4)).image L).card := Set.ncard_coe_finset _
        _ ≤ (Finset.univ.erase j : Finset (ZMod 4)).card := Finset.card_image_le
        _ = 3 := by rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, ZMod.card]
    omega
  have hzmod_ne1 : ∀ i : ZMod 4, i ≠ i + 1 := fun i h => by
    have : (1 : ZMod 4) = 0 := by linear_combination -h
    exact absurd this (by decide)
  have hzmod_ne2 : ∀ i : ZMod 4, i ≠ i + 2 := fun i h => by
    have : (2 : ZMod 4) = 0 := by linear_combination -h
    exact absurd this (by decide)
  have hzmod_ne3 : ∀ i : ZMod 4, i ≠ i - 1 := fun i h => by
    have : (1 : ZMod 4) = 0 := by linear_combination h
    exact absurd this (by decide)
  let z : ZMod 4 → ℂ := fun i => toC (L i - O)
  let u : ZMod 4 → ℂ := fun i => (1 / r : ℂ) * toC (I i - O)
  have hu_norm : ∀ i : ZMod 4, ‖u i‖ = 1 := by
    intro i
    dsimp [u]
    rw [norm_mul, norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg hr.le,
      toC_norm, ← dist_eq_norm, _root_.dist_comm, hI_dist i, one_div, inv_mul_cancel₀ hr.ne']
  have hnoncol_triple : ∀ i j k : ZMod 4, i ≠ j → j ≠ k → i ≠ k →
      ¬ Collinear ℝ ({L i, L j, L k} : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro i j k hij hjk hik
    apply hSquad.2 {L i, L j, L k}
    · rw [S_def]; rintro x (rfl | rfl | rfl) <;> exact ⟨_, rfl⟩
    · rw [Set.ncard_insert_of_notMem, Set.ncard_pair (fun h => hjk (hL_inj h))]
      rintro (h | h)
      · exact hij (hL_inj h)
      · exact hik (hL_inj h)
  have hnoncol_im : ∀ i j k : ZMod 4, i ≠ j → j ≠ k → i ≠ k →
      ((z j - z i) * star (z k - z i)).im ≠ 0 := by
    intro i j k hij hjk hik him
    apply hnoncol_triple i j k hij hjk hik
    have him' : (L j - L i) 1 * (L k - L i) 0 - (L j - L i) 0 * (L k - L i) 1 = 0 := by
      rw [← toC_im_mul_conj (L j - L i) (L k - L i), toC_sub, toC_sub]
      simpa [z, toC_sub] using him
    have hji_ne : L j - L i ≠ 0 := sub_ne_zero.mpr (fun h => hij (hL_inj h.symm))
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨L i, L j - L i, ?_⟩
    rintro x (rfl | rfl | rfl)
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · by_cases h0 : (L j - L i) 0 = 0
      · have h1 : (L j - L i) 1 ≠ 0 := by
          intro h1; apply hji_ne; ext m; fin_cases m <;> assumption
        have hk0 : (L k - L i) 0 = 0 := by
          rw [h0, zero_mul, sub_zero] at him'
          exact (mul_eq_zero.mp him').resolve_left h1
        refine ⟨(L k - L i) 1 / (L j - L i) 1, ?_⟩
        have h0_eq : (L j).ofLp 0 = (L i).ofLp 0 := sub_eq_zero.mp h0
        have hk0_eq : (L k).ofLp 0 = (L i).ofLp 0 := sub_eq_zero.mp hk0
        ext m; fin_cases m <;>
          simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]
        · change (L k).ofLp 0 = ((L k).ofLp 1 - (L i).ofLp 1) / ((L j).ofLp 1 - (L i).ofLp 1) *
              ((L j).ofLp 0 - (L i).ofLp 0) + (L i).ofLp 0
          rw [h0_eq, hk0_eq, sub_self, mul_zero, zero_add]
        · change (L k).ofLp 1 = ((L k).ofLp 1 - (L i).ofLp 1) / ((L j).ofLp 1 - (L i).ofLp 1) *
              ((L j).ofLp 1 - (L i).ofLp 1) + (L i).ofLp 1
          have h1' : (L j).ofLp 1 - (L i).ofLp 1 ≠ 0 := h1
          rw [div_mul_cancel₀ _ h1']; ring
      · refine ⟨(L k - L i) 0 / (L j - L i) 0, ?_⟩
        have h0' : (L j).ofLp 0 - (L i).ofLp 0 ≠ 0 := h0
        have him'' : ((L j).ofLp 1 - (L i).ofLp 1) * ((L k).ofLp 0 - (L i).ofLp 0) -
            ((L j).ofLp 0 - (L i).ofLp 0) * ((L k).ofLp 1 - (L i).ofLp 1) = 0 := him'
        ext m; fin_cases m <;>
          simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]
        · change (L k).ofLp 0 = ((L k).ofLp 0 - (L i).ofLp 0) / ((L j).ofLp 0 - (L i).ofLp 0) *
              ((L j).ofLp 0 - (L i).ofLp 0) + (L i).ofLp 0
          rw [div_mul_cancel₀ _ h0']; ring
        · change (L k).ofLp 1 = ((L k).ofLp 0 - (L i).ofLp 0) / ((L j).ofLp 0 - (L i).ofLp 0) *
              ((L j).ofLp 1 - (L i).ofLp 1) + (L i).ofLp 1
          have h1 : ((L k).ofLp 0 - (L i).ofLp 0) / ((L j).ofLp 0 - (L i).ofLp 0) *
              ((L j).ofLp 1 - (L i).ofLp 1) = (L k).ofLp 1 - (L i).ofLp 1 := by
            field_simp [h0']; linarith
          rw [h1]; ring
  have hperp : ∀ i : ZMod 4, inner ℝ (I i - O) (L (i + 1) - L i) = 0 :=
    fun i => tangent_line_perp hr (hne_adj i) (hI_col i) (hI_dist i) (hI_uniq i)
  have hside_re : ∀ i : ZMod 4, (z i * star (u i)).re = r ∧ (z (i + 1) * star (u i)).re = r := by
    intro i
    obtain ⟨p₀, v₀, hp₀⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).mp (hI_col i)
    obtain ⟨sI, hsI⟩ := hp₀ (I i) (by simp)
    obtain ⟨s0, hs0⟩ := hp₀ (L i) (by simp)
    obtain ⟨s1, hs1⟩ := hp₀ (L (i + 1)) (by simp)
    have hvs : L (i + 1) - L i = (s1 - s0) • v₀ := by
      rw [hs1, hs0, vadd_eq_add, vadd_eq_add]; module
    have hs10 : s1 - s0 ≠ 0 := by
      intro h0; apply hne_adj i; rw [← sub_eq_zero, ← neg_eq_zero, neg_sub, hvs, h0, zero_smul]
    have h_inner_eq : ∀ y : EuclideanSpace ℝ (Fin 2),
        (toC (y - O) * star (u i)).re = inner ℝ (y - O) (I i - O) / r := by
      intro y
      dsimp [u]
      rw [map_mul, map_div₀, map_one, Complex.conj_ofReal, one_div]
      calc (toC (y - O) * ((r : ℂ)⁻¹ * starRingEnd ℂ (toC (I i - O)))).re
          = (((r⁻¹ : ℝ) : ℂ) * (toC (y - O) * star (toC (I i - O)))).re := by
            congr 1; rw [Complex.star_def]; push_cast; ring
        _ = inner ℝ (y - O) (I i - O) / r := by
            rw [Complex.re_ofReal_mul, toC_re_mul_conj]; ring
    have hLi_I : inner ℝ (L i - I i) (I i - O) = 0 := by
      have hsub0 : L i - I i = (s0 - sI) • v₀ := by
        rw [hs0, hsI, vadd_eq_add, vadd_eq_add]; module
      have hsub : L i - I i = ((s0 - sI) / (s1 - s0)) • (L (i + 1) - L i) := by
        rw [hsub0, hvs, smul_smul, div_mul_cancel₀ _ hs10]
      rw [hsub, real_inner_smul_left, real_inner_comm, hperp i, mul_zero]
    have hLi1_I : inner ℝ (L (i + 1) - I i) (I i - O) = 0 := by
      have hsub0 : L (i + 1) - I i = (s1 - sI) • v₀ := by
        rw [hs1, hsI, vadd_eq_add, vadd_eq_add]; module
      have hsub : L (i + 1) - I i = ((s1 - sI) / (s1 - s0)) • (L (i + 1) - L i) := by
        rw [hsub0, hvs, smul_smul, div_mul_cancel₀ _ hs10]
      rw [hsub, real_inner_smul_left, real_inner_comm, hperp i, mul_zero]
    have hIO_sq : inner ℝ (I i - O) (I i - O) = r ^ 2 := by
      rw [real_inner_self_eq_norm_sq, ← dist_eq_norm, _root_.dist_comm, hI_dist i]
    constructor
    · dsimp [z]; rw [← Complex.star_def, h_inner_eq (L i)]
      have : L i - O = (L i - I i) + (I i - O) := by abel
      rw [this, inner_add_left, hLi_I, zero_add, hIO_sq]
      field_simp [hr.ne']
    · dsimp [z]; rw [← Complex.star_def, h_inner_eq (L (i + 1))]
      have : L (i + 1) - O = (L (i + 1) - I i) + (I i - O) := by abel
      rw [this, inner_add_left, hLi1_I, zero_add, hIO_sq]
      field_simp [hr.ne']
  have hhalf_plane : ∀ i k : ZMod 4, (z k * star (u i)).re ≤ r := by
    intro i k
    by_contra hgt
    push Not at hgt
    let ℓ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y => (toC (y - O) * star (u i)).re - r
    have hℓ_aff : ∀ (s t : ℝ) (a b : EuclideanSpace ℝ (Fin 2)), s + t = 1 →
        ℓ (s • a + t • b) = s * ℓ a + t * ℓ b := by
      intro s t a b hst
      dsimp [ℓ]
      have hsub : s • a + t • b - O = s • (a - O) + t • (b - O) := by
        calc s • a + t • b - O = s • a + t • b - (s + t) • O := by rw [hst, one_smul]
          _ = s • (a - O) + t • (b - O) := by rw [add_smul, smul_sub, smul_sub]; abel
      rw [hsub, toC_add, toC_smul, toC_smul, add_mul, mul_assoc, mul_assoc, Complex.add_re,
        Complex.re_ofReal_mul, Complex.re_ofReal_mul]
      calc s * (toC (a - O) * star (u i)).re + t * (toC (b - O) * star (u i)).re - r
          = s * (toC (a - O) * star (u i)).re + t * (toC (b - O) * star (u i)).re - (s + t) * r := by
            rw [hst, one_mul]
        _ = s * ((toC (a - O) * star (u i)).re - r) + t * ((toC (b - O) * star (u i)).re - r) := by
            ring
    have hℓ_O : ℓ O = -r := by simp [ℓ, toC]
    have hℓ_i : ℓ (L i) = 0 := by dsimp [ℓ, z] at *; rw [(hside_re i).1, sub_self]
    have hℓ_i1 : ℓ (L (i + 1)) = 0 := by dsimp [ℓ, z] at *; rw [(hside_re i).2, sub_self]
    have hℓ_k : 0 < ℓ (L k) := sub_pos.mpr hgt
    have hex_neg : ∃ m : ZMod 4, ℓ (L m) < 0 := by
      by_contra hno
      push Not at hno
      have hsub : convexHull ℝ S ⊆ {y | 0 ≤ ℓ y} := by
        refine convexHull_min ?_ ?_
        · rw [S_def]; rintro _ ⟨m, rfl⟩; exact hno m
        · intro a ha b hb s t hs ht hst
          change 0 ≤ ℓ (s • a + t • b)
          rw [hℓ_aff s t a b hst]
          exact add_nonneg (mul_nonneg hs ha) (mul_nonneg ht hb)
      have hO0 : 0 ≤ ℓ O := hsub hO_mem
      linarith [hℓ_O]
    rcases hex_neg with ⟨m, hℓ_m⟩
    have hkm_pos : 0 < ℓ (L k) - ℓ (L m) := by linarith
    let α : ℝ := ℓ (L k) / (ℓ (L k) - ℓ (L m))
    let β : ℝ := -ℓ (L m) / (ℓ (L k) - ℓ (L m))
    have hα : 0 < α := div_pos hℓ_k hkm_pos
    have hβ : 0 < β := div_pos (neg_pos.mpr hℓ_m) hkm_pos
    have hαβ : α + β = 1 := by dsimp [α, β]; field_simp [hkm_pos.ne']; ring
    let q : EuclideanSpace ℝ (Fin 2) := α • L m + β • L k
    have hℓ_q : ℓ q = 0 := by
      dsimp [q]; rw [hℓ_aff α β (L m) (L k) hαβ]
      dsimp [α, β]; field_simp [hkm_pos.ne']; ring
    have hki : k ≠ i := fun h => by subst h; linarith
    have hki1 : k ≠ i + 1 := fun h => by subst h; linarith
    have hmi : m ≠ i := fun h => by subst h; linarith
    have hmi1 : m ≠ i + 1 := fun h => by subst h; linarith
    have hii1 : i ≠ i + 1 := fun h => hne_adj i (congrArg L h)
    have hcol_q : Collinear ℝ ({q, L i, L (i + 1)} : Set (EuclideanSpace ℝ (Fin 2))) := by
      have hq_re : (toC (q - O) * star (u i)).re = r := by
        have : (toC (q - O) * star (u i)).re - r = 0 := hℓ_q
        linarith
      have h_im0 : ((toC (L (i + 1) - L i)) * star (toC (q - L i))).im = 0 := by
        have h1 : (toC (L (i + 1) - L i) * star (u i)).re = 0 := by
          rw [show L (i + 1) - L i = (L (i + 1) - O) - (L i - O) by abel, toC_sub, sub_mul,
            Complex.sub_re]
          exact sub_eq_zero.mpr (by rw [(hside_re i).2, (hside_re i).1])
        have h2 : (toC (q - L i) * star (u i)).re = 0 := by
          rw [show q - L i = (q - O) - (L i - O) by abel, toC_sub, sub_mul, Complex.sub_re]
          exact sub_eq_zero.mpr (by rw [hq_re, (hside_re i).1])
        let a : ℝ := (toC (L (i + 1) - L i) * star (u i)).im
        let b : ℝ := (toC (q - L i) * star (u i)).im
        have h3 : toC (L (i + 1) - L i) * star (u i) = Complex.I * (a : ℂ) := by
          apply Complex.ext
          · simpa [Complex.I_re, Complex.I_im] using h1
          · simp [a, Complex.I_re, Complex.I_im]
        have h4 : toC (q - L i) * star (u i) = Complex.I * (b : ℂ) := by
          apply Complex.ext
          · simpa [Complex.I_re, Complex.I_im] using h2
          · simp [b, Complex.I_re, Complex.I_im]
        have hu1 : u i * star (u i) = 1 := by
          rw [Complex.star_def, Complex.mul_conj, ← Complex.sq_norm, hu_norm i]; norm_num
        have hprod : toC (L (i + 1) - L i) * star (toC (q - L i)) =
            (toC (L (i + 1) - L i) * star (u i)) * star (toC (q - L i) * star (u i)) := by
          simp only [Complex.star_def, map_mul]
          calc toC (L (i + 1) - L i) * starRingEnd ℂ (toC (q - L i))
              = toC (L (i + 1) - L i) * (u i * star (u i)) * starRingEnd ℂ (toC (q - L i)) := by
                rw [hu1, mul_one]
            _ = (toC (L (i + 1) - L i) * starRingEnd ℂ (u i)) *
                  (starRingEnd ℂ (toC (q - L i)) * starRingEnd ℂ (starRingEnd ℂ (u i))) := by
                rw [Complex.star_def, starRingEnd_self_apply]; ring
        rw [hprod, h3, h4, star_mul, Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
        have : Complex.I * (a : ℂ) * ((b : ℂ) * -Complex.I) = ((a * b : ℝ) : ℂ) := by
          push_cast; ring_nf; rw [Complex.I_sq]; ring
        rw [this, Complex.ofReal_im]
      have h_det0 : (L (i + 1) - L i) 1 * (q - L i) 0 - (L (i + 1) - L i) 0 * (q - L i) 1 = 0 := by
        rw [← toC_im_mul_conj]; exact h_im0
      have hv_ne : L (i + 1) - L i ≠ 0 := sub_ne_zero.mpr (hne_adj i).symm
      rw [collinear_iff_exists_forall_eq_smul_vadd]
      refine ⟨L i, L (i + 1) - L i, ?_⟩
      rintro x (rfl | rfl | rfl)
      · by_cases h0 : (L (i + 1) - L i) 0 = 0
        · have h1 : (L (i + 1) - L i) 1 ≠ 0 := by
            intro h1; apply hv_ne; ext j; fin_cases j <;> assumption
          have hq0 : (q - L i) 0 = 0 := by
            rw [h0, zero_mul, sub_zero] at h_det0
            exact (mul_eq_zero.mp h_det0).resolve_left h1
          refine ⟨(q - L i) 1 / (L (i + 1) - L i) 1, ?_⟩
          have h0_eq : (L (i + 1)).ofLp 0 = (L i).ofLp 0 := sub_eq_zero.mp h0
          have hq0_eq : q.ofLp 0 = (L i).ofLp 0 := sub_eq_zero.mp hq0
          ext j; fin_cases j <;>
            simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]
          · change q.ofLp 0 = (q.ofLp 1 - (L i).ofLp 1) / ((L (i + 1)).ofLp 1 - (L i).ofLp 1) *
                ((L (i + 1)).ofLp 0 - (L i).ofLp 0) + (L i).ofLp 0
            rw [h0_eq, hq0_eq, sub_self, mul_zero, zero_add]
          · change q.ofLp 1 = (q.ofLp 1 - (L i).ofLp 1) / ((L (i + 1)).ofLp 1 - (L i).ofLp 1) *
                ((L (i + 1)).ofLp 1 - (L i).ofLp 1) + (L i).ofLp 1
            have h1' : (L (i + 1)).ofLp 1 - (L i).ofLp 1 ≠ 0 := h1
            rw [div_mul_cancel₀ _ h1']; ring
        · refine ⟨(q - L i) 0 / (L (i + 1) - L i) 0, ?_⟩
          have h0' : (L (i + 1)).ofLp 0 - (L i).ofLp 0 ≠ 0 := h0
          have hdet0' : ((L (i + 1)).ofLp 1 - (L i).ofLp 1) * (q.ofLp 0 - (L i).ofLp 0) -
              ((L (i + 1)).ofLp 0 - (L i).ofLp 0) * (q.ofLp 1 - (L i).ofLp 1) = 0 := h_det0
          ext j; fin_cases j <;>
            simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]
          · change q.ofLp 0 = (q.ofLp 0 - (L i).ofLp 0) / ((L (i + 1)).ofLp 0 - (L i).ofLp 0) *
                ((L (i + 1)).ofLp 0 - (L i).ofLp 0) + (L i).ofLp 0
            rw [div_mul_cancel₀ _ h0']; ring
          · change q.ofLp 1 = (q.ofLp 0 - (L i).ofLp 0) / ((L (i + 1)).ofLp 0 - (L i).ofLp 0) *
                ((L (i + 1)).ofLp 1 - (L i).ofLp 1) + (L i).ofLp 1
            have : (q.ofLp 0 - (L i).ofLp 0) / ((L (i + 1)).ofLp 0 - (L i).ofLp 0) *
                ((L (i + 1)).ofLp 1 - (L i).ofLp 1) = q.ofLp 1 - (L i).ofLp 1 := by
              field_simp [h0']; linarith
            rw [this]; ring
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
    obtain ⟨p₀, v₀, hp₀⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).mp hcol_q
    obtain ⟨sq, hsq⟩ := hp₀ q (by simp)
    obtain ⟨s0, hs0⟩ := hp₀ (L i) (by simp)
    obtain ⟨s1, hs1⟩ := hp₀ (L (i + 1)) (by simp)
    have hq_eq : q - L i = ((sq - s0) / (s1 - s0)) • (L (i + 1) - L i) := by
      have hs10 : s1 - s0 ≠ 0 := by
        intro h0; apply hne_adj i
        have hs_eq : s0 = s1 := (sub_eq_zero.mp h0).symm
        rw [hs0, hs1, hs_eq]
      have hq1 : q - L i = (sq - s0) • v₀ := by rw [hsq, hs0, vadd_eq_add, vadd_eq_add]; module
      have hq2 : L (i + 1) - L i = (s1 - s0) • v₀ := by rw [hs1, hs0, vadd_eq_add, vadd_eq_add]; module
      rw [hq1, hq2, smul_smul, div_mul_cancel₀ _ hs10]
    let t : ℝ := (sq - s0) / (s1 - s0)
    have hq_seg_eq : q = (1 - t) • L i + t • L (i + 1) := by
      have : q = L i + t • (L (i + 1) - L i) := by rw [← hq_eq]; abel
      rw [this, smul_sub]; simp only [sub_smul, one_smul]; abel
    have htri_sub : ∀ a b c : EuclideanSpace ℝ (Fin 2), a ∈ S → b ∈ S → c ∈ S →
        convexHull ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) ⊆ convexHull ℝ S := by
      intro a b c ha hb hc
      refine convexHull_min ?_ (convex_convexHull ℝ S)
      rintro x (rfl | rfl | rfl) <;> exact subset_convexHull ℝ S ‹_›
    have hLa_S : ∀ j : ZMod 4, L j ∈ S := fun j => by rw [S_def]; exact ⟨j, rfl⟩
    by_cases ht0 : t ≤ 0
    · by_cases ht_eq : t = 0
      · exfalso
        have hqLi : q = L i := by rw [hq_seg_eq, ht_eq]; simp
        have hcol_kmi : Collinear ℝ ({L i, L m, L k} : Set (EuclideanSpace ℝ (Fin 2))) := by
          rw [collinear_iff_exists_forall_eq_smul_vadd]
          refine ⟨L m, L k - L m, ?_⟩
          rintro x (rfl | rfl | rfl)
          · refine ⟨β, ?_⟩
            rw [← hqLi]; dsimp [q]
            have : α = 1 - β := by linarith
            rw [this]; module
          · exact ⟨0, by simp⟩
          · exact ⟨1, by simp⟩
        exact hnoncol_triple i m k hmi.symm (fun h => by subst h; linarith) hki.symm hcol_kmi
      · have ht_neg : t < 0 := lt_of_le_of_ne ht0 ht_eq
        have hLi_eq : L i = ((1 - t)⁻¹ * α) • L m + ((1 - t)⁻¹ * β) • L k + (-(t / (1 - t))) • L (i + 1) := by
          have h1 : (1 - t) • L i = q - t • L (i + 1) := by rw [hq_seg_eq]; module
          have h2 : L i = (1 - t)⁻¹ • (q - t • L (i + 1)) := by
            rw [← h1, smul_smul, inv_mul_cancel₀ (by linarith), one_smul]
          rw [h2]; dsimp [q]; simp only [div_eq_inv_mul]; module
        have hLi_int : L i ∈ interior (convexHull ℝ S) := by
          refine interior_mono (htri_sub (L m) (L k) (L (i + 1)) (hLa_S m) (hLa_S k) (hLa_S (i + 1))) ?_
          rw [hLi_eq]
          refine mem_interior_convexHull_triangle ?_ (mul_pos (inv_pos.mpr (by linarith [ht_neg])) hα)
            (mul_pos (inv_pos.mpr (by linarith [ht_neg])) hβ)
            (by rw [← neg_div]; exact div_pos (neg_pos.mpr ht_neg) (by linarith [ht_neg])) ?_
          · have : (toC (L k - L m) * star (toC (L (i + 1) - L m))).im =
                ((z k - z m) * star (z (i + 1) - z m)).im := by simp [z, toC_sub]
            rw [this]
            exact hnoncol_im m k (i + 1) (fun h => by subst h; linarith) hki1 hmi1
          · field_simp [show (1 - t : ℝ) ≠ 0 by linarith [ht_neg]]; linarith [hαβ]
        have hLi_seg : L i ∈ segment ℝ (L i) (L (i + 1)) := left_mem_segment ℝ (L i) (L (i + 1))
        have h_empty := horder i
        rw [Set.eq_empty_iff_forall_notMem] at h_empty
        exact h_empty (L i) ⟨hLi_seg, hLi_int⟩
    · have ht_pos : 0 < t := lt_of_not_ge ht0
      by_cases ht1 : t < 1
      · have hq_int : q ∈ interior (convexHull ℝ S) := by
          have hp_plus : (1 / 2 : ℝ) • q + (1 / 2 : ℝ) • L k ∈ interior (convexHull ℝ S) := by
            refine interior_mono (htri_sub (L i) (L (i + 1)) (L k) (hLa_S i) (hLa_S (i + 1)) (hLa_S k)) ?_
            rw [hq_seg_eq, smul_add, smul_smul, smul_smul]
            refine mem_interior_convexHull_triangle ?_ (by linarith) (by linarith) (by norm_num) (by ring)
            have : (toC (L (i + 1) - L i) * star (toC (L k - L i))).im =
                ((z (i + 1) - z i) * star (z k - z i)).im := by simp [z, toC_sub]
            rw [this]
            exact hnoncol_im i (i + 1) k hii1 hki1.symm hki.symm
          have hp_minus : (1 / 2 : ℝ) • q + (1 / 2 : ℝ) • L m ∈ interior (convexHull ℝ S) := by
            refine interior_mono (htri_sub (L i) (L (i + 1)) (L m) (hLa_S i) (hLa_S (i + 1)) (hLa_S m)) ?_
            rw [hq_seg_eq, smul_add, smul_smul, smul_smul]
            refine mem_interior_convexHull_triangle ?_ (by linarith) (by linarith) (by norm_num) (by ring)
            have : (toC (L (i + 1) - L i) * star (toC (L m - L i))).im =
                ((z (i + 1) - z i) * star (z m - z i)).im := by simp [z, toC_sub]
            rw [this]
            exact hnoncol_im i (i + 1) m hii1 hmi1.symm hmi.symm
          have hq_mid : q = β • ((1 / 2 : ℝ) • q + (1 / 2 : ℝ) • L k) +
              α • ((1 / 2 : ℝ) • q + (1 / 2 : ℝ) • L m) := by
            have hsum1 : β • q + α • q = q := by rw [← add_smul, add_comm β α, hαβ, one_smul]
            have hsum2 : β • L k + α • L m = q := by dsimp [q]; abel
            calc q = (1 / 2 : ℝ) • (q + q) := by module
              _ = (1 / 2 : ℝ) • ((β • q + α • q) + (β • L k + α • L m)) := by rw [hsum1, hsum2]
              _ = β • ((1 / 2 : ℝ) • q + (1 / 2 : ℝ) • L k) +
                  α • ((1 / 2 : ℝ) • q + (1 / 2 : ℝ) • L m) := by module
          rw [hq_mid]
          exact (convex_convexHull ℝ S).interior hp_plus hp_minus hβ.le hα.le (by linarith)
        have hq_seg : q ∈ segment ℝ (L i) (L (i + 1)) := by
          rw [hq_seg_eq]; exact ⟨1 - t, t, by linarith, ht_pos.le, by ring, rfl⟩
        have h_empty := horder i
        rw [Set.eq_empty_iff_forall_notMem] at h_empty
        exact h_empty q ⟨hq_seg, hq_int⟩
      · have ht_ge1 : 1 ≤ t := le_of_not_gt ht1
        by_cases ht_eq1 : t = 1
        · exfalso
          have hqLi1 : q = L (i + 1) := by rw [hq_seg_eq, ht_eq1]; simp
          have hcol_kmi1 : Collinear ℝ ({L (i + 1), L m, L k} : Set (EuclideanSpace ℝ (Fin 2))) := by
            rw [collinear_iff_exists_forall_eq_smul_vadd]
            refine ⟨L m, L k - L m, ?_⟩
            rintro x (rfl | rfl | rfl)
            · refine ⟨β, ?_⟩
              rw [← hqLi1]; dsimp [q]
              have : α = 1 - β := by linarith
              rw [this]; module
            · exact ⟨0, by simp⟩
            · exact ⟨1, by simp⟩
          exact hnoncol_triple (i + 1) m k hmi1.symm (fun h => by subst h; linarith) hki1.symm hcol_kmi1
        · have ht_gt1 : 1 < t := lt_of_le_of_ne ht_ge1 (Ne.symm ht_eq1)
          have hLi1_eq : L (i + 1) = (t⁻¹ * α) • L m + (t⁻¹ * β) • L k + (1 - t⁻¹) • L i := by
            have h1 : t • L (i + 1) = q - (1 - t) • L i := by rw [hq_seg_eq]; module
            have h2 : L (i + 1) = t⁻¹ • (q - (1 - t) • L i) := by
              rw [← h1, smul_smul, inv_mul_cancel₀ ht_pos.ne', one_smul]
            have h1t_inv : -(t⁻¹ * (1 - t)) = 1 - t⁻¹ := by field_simp [ht_pos.ne']; ring
            rw [h2]; dsimp [q]; rw [← h1t_inv]; module
          have hLi1_int : L (i + 1) ∈ interior (convexHull ℝ S) := by
            refine interior_mono (htri_sub (L m) (L k) (L i) (hLa_S m) (hLa_S k) (hLa_S i)) ?_
            rw [hLi1_eq]
            have htinv_pos : 0 < t⁻¹ := inv_pos.mpr ht_pos
            have htinv_lt1 : t⁻¹ < 1 := inv_lt_one_of_one_lt₀ ht_gt1
            refine mem_interior_convexHull_triangle ?_ (mul_pos htinv_pos hα) (mul_pos htinv_pos hβ)
              (by linarith) ?_
            · have : (toC (L k - L m) * star (toC (L i - L m))).im =
                  ((z k - z m) * star (z i - z m)).im := by simp [z, toC_sub]
              rw [this]
              exact hnoncol_im m k i (fun h => by subst h; linarith) hki hmi
            · field_simp [ht_pos.ne']; linarith [hαβ]
          have hLi1_seg : L (i + 1) ∈ segment ℝ (L i) (L (i + 1)) := right_mem_segment ℝ (L i) (L (i + 1))
          have h_empty := horder i
          rw [Set.eq_empty_iff_forall_notMem] at h_empty
          exact h_empty (L (i + 1)) ⟨hLi1_seg, hLi1_int⟩
  -- Now deduce I i is strictly between L i and L (i + 1), and signed distances
  have hside_lt : ∀ i k : ZMod 4, k ≠ i → k ≠ i + 1 → (z k * star (u i)).re < r := by
    intro i k hki hki1
    refine lt_of_le_of_ne (hhalf_plane i k) ?_
    intro heq
    apply hnoncol_im i (i + 1) k (fun h => hne_adj i (congrArg L h)) hki1.symm hki.symm
    let a : ℝ := ((z (i + 1) - z i) * star (u i)).im
    let b : ℝ := ((z k - z i) * star (u i)).im
    have h1 : (z (i + 1) - z i) * star (u i) = Complex.I * (a : ℂ) := by
      apply Complex.ext
      · have hre : ((z (i + 1) - z i) * star (u i)).re = 0 := by
          rw [sub_mul, Complex.sub_re, (hside_re i).2, (hside_re i).1, sub_self]
        simpa [Complex.I_re, Complex.I_im] using hre
      · simp [a, Complex.I_re, Complex.I_im]
    have h2 : (z k - z i) * star (u i) = Complex.I * (b : ℂ) := by
      apply Complex.ext
      · have hre : ((z k - z i) * star (u i)).re = 0 := by
          rw [sub_mul, Complex.sub_re, heq, (hside_re i).1, sub_self]
        simpa [Complex.I_re, Complex.I_im] using hre
      · simp [b, Complex.I_re, Complex.I_im]
    have hu1 : u i * star (u i) = 1 := by
      rw [Complex.star_def, Complex.mul_conj, ← Complex.sq_norm, hu_norm i]; norm_num
    have hprod : (z (i + 1) - z i) * star (z k - z i) =
        ((z (i + 1) - z i) * star (u i)) * star ((z k - z i) * star (u i)) := by
      simp only [Complex.star_def, map_mul]
      calc (z (i + 1) - z i) * starRingEnd ℂ (z k - z i)
          = (z (i + 1) - z i) * (u i * star (u i)) * starRingEnd ℂ (z k - z i) := by
            rw [hu1, mul_one]
        _ = (z (i + 1) - z i) * starRingEnd ℂ (u i) *
              (starRingEnd ℂ (z k - z i) * starRingEnd ℂ (starRingEnd ℂ (u i))) := by
            rw [Complex.star_def, starRingEnd_self_apply]; ring
    rw [hprod, h1, h2, star_mul, Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
    have : Complex.I * (a : ℂ) * ((b : ℂ) * -Complex.I) = ((a * b : ℝ) : ℂ) := by
      push_cast; ring_nf; rw [Complex.I_sq]; ring
    rw [this, Complex.ofReal_im]
  -- Define s_left i = (z i * star (u i)).im and s_right i = (z (i + 1) * star (u i)).im
  let s_l : ZMod 4 → ℝ := fun i => (z i * star (u i)).im
  let s_r : ZMod 4 → ℝ := fun i => (z (i + 1) * star (u i)).im
  have hz_ul : ∀ i : ZMod 4, z i = (r + Complex.I * s_l i) * u i := by
    intro i
    have hu1 : u i * star (u i) = 1 := by
      rw [Complex.star_def, Complex.mul_conj, ← Complex.sq_norm, hu_norm i]; norm_num
    have h1 : z i * star (u i) = r + Complex.I * s_l i := by
      apply Complex.ext
      · simpa [Complex.I_re, Complex.I_im] using (hside_re i).1
      · simp [s_l, Complex.I_re, Complex.I_im]
    calc z i = (z i * star (u i)) * u i := by rw [mul_assoc, mul_comm (star (u i)), hu1, mul_one]
      _ = (r + Complex.I * s_l i) * u i := by rw [h1]
  have hz_ur : ∀ i : ZMod 4, z (i + 1) = (r + Complex.I * s_r i) * u i := by
    intro i
    have hu1 : u i * star (u i) = 1 := by
      rw [Complex.star_def, Complex.mul_conj, ← Complex.sq_norm, hu_norm i]; norm_num
    have h1 : z (i + 1) * star (u i) = r + Complex.I * s_r i := by
      apply Complex.ext
      · simpa [Complex.I_re, Complex.I_im] using (hside_re i).2
      · simp [s_r, Complex.I_re, Complex.I_im]
    calc z (i + 1) = (z (i + 1) * star (u i)) * u i := by rw [mul_assoc, mul_comm (star (u i)), hu1, mul_one]
      _ = (r + Complex.I * s_r i) * u i := by rw [h1]
  -- By Cauchy-Schwarz, (toC (I i - O) * star (u j)).re ≤ r, so s_l i * s_r i < 0
  have hI_half : ∀ i j : ZMod 4, (toC (I i - O) * star (u j)).re ≤ r := by
    intro i j
    have hcs : (toC (I i - O) * star (u j)).re ≤ ‖toC (I i - O) * star (u j)‖ := Complex.re_le_norm _
    rw [norm_mul, norm_star, hu_norm j, mul_one, toC_norm, ← dist_eq_norm,
      _root_.dist_comm, hI_dist i] at hcs
    exact hcs
  have hs_ne0 := unit78_s_ne0 L I O r hr z u s_l s_r (fun _ => rfl) (fun _ => rfl) hz_ul hz_ur
    hI_dist hI_uniq hperp hnoncol_im
  have hsl_ne0 : ∀ i : ZMod 4, s_l i ≠ 0 := hs_ne0.1
  have hsr_ne0 : ∀ i : ZMod 4, s_r i ≠ 0 := hs_ne0.2
  have hsl_sr_neg : ∀ i : ZMod 4, s_l i * s_r i < 0 := by
    refine hsl_sr_neg_aux z u (fun i => toC (I i - O)) s_l s_r r hz_ul hz_ur ?_ hsl_ne0 hsr_ne0 ?_
      hside_re hside_lt hI_half
    · intro i
      dsimp [u]; rw [← mul_assoc, show (r : ℂ) * (1 / r : ℂ) = 1 by field_simp [hr.ne'], one_mul]
    · intro i hzeq
      apply hne_adj i
      have : ‖L i - L (i + 1)‖ = 0 := by
        rw [← toC_norm (L i - L (i + 1)), ← sub_sub_sub_cancel_right (L i) (L (i + 1)) O, toC_sub]
        have hdz : toC (L i - O) - toC (L (i + 1) - O) = 0 := sub_eq_zero.mpr hzeq
        rw [hdz, norm_zero]
      exact sub_eq_zero.mp (norm_eq_zero.mp this)
  -- Define d k = √(‖z k‖^2 - r^2) > 0, and show |s_l i| = d i, |s_r i| = d (i + 1)
  exact unit78_phase2 L S S_def harea O r hO_mem hr z u s_l s_r (fun _ => rfl) hu_norm hz_ul hz_ur hsl_ne0 hsr_ne0 hsl_sr_neg hside_re hside_lt hhalf_plane (hnoncol_im 0 1 2 (by decide) (by decide) (by decide))

end Thsis.Unit78
