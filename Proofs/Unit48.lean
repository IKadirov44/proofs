import Statements.PutnamBench.Putnam1967A5

open Nat Topology Filter
open PutnamBench

namespace Thsis.Unit48

private lemma steinerY_props (S : Set (ℝ × ℝ))
    (hSm : MeasurableSet S)
    (hSbnd : ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ S, |p.1| ≤ M ∧ |p.2| ≤ M)
    (hSproj : MeasurableSet {x : ℝ | (Prod.mk x ⁻¹' S).Nonempty})
    (hSdiam : ∀ p ∈ S, ∀ q ∈ S, (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 ≤ 1) :
    let S' : Set (ℝ × ℝ) :=
      {p | (Prod.mk p.1 ⁻¹' S).Nonempty ∧ |p.2| ≤ (MeasureTheory.volume (Prod.mk p.1 ⁻¹' S)).toReal / 2}
    MeasurableSet S' ∧
    MeasureTheory.volume S' = MeasureTheory.volume S ∧
    (∃ M' : ℝ, 0 ≤ M' ∧ ∀ p ∈ S', |p.1| ≤ M' ∧ |p.2| ≤ M') ∧
    (∀ p ∈ S', ∀ q ∈ S', (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 ≤ 1) ∧
    (∀ x y : ℝ, (x, y) ∈ S' ↔ (x, -y) ∈ S') ∧
    MeasurableSet {y : ℝ | (Prod.mk y ⁻¹' (Prod.swap '' S')).Nonempty} := by
  intro S'
  obtain ⟨M, hM0, hM⟩ := hSbnd
  let h : ℝ → ℝ := fun x => (MeasureTheory.volume (Prod.mk x ⁻¹' S)).toReal
  have hm_meas : Measurable (fun x : ℝ => MeasureTheory.volume (Prod.mk x ⁻¹' S)) :=
    measurable_measure_prodMk_left hSm
  have hh_meas : Measurable h := hm_meas.ennreal_toReal
  have hS'_meas : MeasurableSet S' := by
    have h1 : MeasurableSet {p : ℝ × ℝ | (Prod.mk p.1 ⁻¹' S).Nonempty} :=
      hSproj.preimage measurable_fst
    have h2 : MeasurableSet {p : ℝ × ℝ | |p.2| ≤ h p.1 / 2} :=
      measurableSet_le (measurable_snd.norm) ((hh_meas.comp measurable_fst).div_const 2)
    exact h1.inter h2
  have hslice_fin : ∀ x : ℝ, MeasureTheory.volume (Prod.mk x ⁻¹' S) ≠ ⊤ := by
    intro x
    have hsub : Prod.mk x ⁻¹' S ⊆ Set.Icc (-M) M := by
      intro y hy
      have := (hM (x, y) hy).2
      rw [abs_le] at this
      exact this
    exact ne_top_of_le_ne_top (by simp) (MeasureTheory.measure_mono hsub)
  have hvol : MeasureTheory.volume S' = MeasureTheory.volume S := by
    rw [MeasureTheory.Measure.volume_eq_prod ℝ ℝ,
      MeasureTheory.Measure.prod_apply hS'_meas, MeasureTheory.Measure.prod_apply hSm]
    refine MeasureTheory.lintegral_congr fun x => ?_
    by_cases hne : (Prod.mk x ⁻¹' S).Nonempty
    · have hslice_eq : Prod.mk x ⁻¹' S' = Set.Icc (-(h x / 2)) (h x / 2) := by
        ext y
        simp only [Set.mem_preimage, Set.mem_setOf_eq, S', hne, true_and, Set.mem_Icc, abs_le]
        rfl
      rw [hslice_eq, Real.volume_Icc]
      have hh0 : 0 ≤ h x := ENNReal.toReal_nonneg
      rw [show h x / 2 - -(h x / 2) = h x by ring]
      exact ENNReal.ofReal_toReal (hslice_fin x)
    · have h1 : Prod.mk x ⁻¹' S = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
      have h2 : Prod.mk x ⁻¹' S' = ∅ := by
        ext y
        simp [S', hne]
      rw [h1, h2]
  have hbnd : ∃ M' : ℝ, 0 ≤ M' ∧ ∀ p ∈ S', |p.1| ≤ M' ∧ |p.2| ≤ M' := by
    refine ⟨M, hM0, fun p ⟨⟨y₀, hy₀⟩, hp2⟩ => ?_⟩
    refine ⟨(hM (p.1, y₀) hy₀).1, ?_⟩
    have hsub : Prod.mk p.1 ⁻¹' S ⊆ Set.Icc (-M) M := fun y hy => abs_le.mp (hM (p.1, y) hy).2
    have hle : MeasureTheory.volume (Prod.mk p.1 ⁻¹' S) ≤ MeasureTheory.volume (Set.Icc (-M) M) :=
      MeasureTheory.measure_mono hsub
    have htoReal : h p.1 ≤ 2 * M := by
      have hfin : MeasureTheory.volume (Set.Icc (-M) M) ≠ ⊤ := by simp
      have hle' := ENNReal.toReal_mono hfin hle
      rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)] at hle'
      linarith
    linarith
  have hdiam : ∀ p ∈ S', ∀ q ∈ S', (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 ≤ 1 := by
    intro p ⟨hp_ne, hp2⟩ q ⟨hq_ne, hq2⟩
    have h_bdd : ∀ x, BddBelow (Prod.mk x ⁻¹' S) ∧ BddAbove (Prod.mk x ⁻¹' S) := fun x =>
      ⟨⟨-M, fun y hy => (abs_le.mp (hM (x, y) hy).2).1⟩,
       ⟨M, fun y hy => (abs_le.mp (hM (x, y) hy).2).2⟩⟩
    set a₁ := sInf (Prod.mk p.1 ⁻¹' S)
    set b₁ := sSup (Prod.mk p.1 ⁻¹' S)
    set a₂ := sInf (Prod.mk q.1 ⁻¹' S)
    set b₂ := sSup (Prod.mk q.1 ⁻¹' S)
    have ha₁_le_b₁ : a₁ ≤ b₁ := by
      obtain ⟨y, hy⟩ := hp_ne
      exact le_trans (csInf_le (h_bdd p.1).1 hy) (le_csSup (h_bdd p.1).2 hy)
    have ha₂_le_b₂ : a₂ ≤ b₂ := by
      obtain ⟨y, hy⟩ := hq_ne
      exact le_trans (csInf_le (h_bdd q.1).1 hy) (le_csSup (h_bdd q.1).2 hy)
    have hh₁ : h p.1 ≤ b₁ - a₁ := by
      have hsub : Prod.mk p.1 ⁻¹' S ⊆ Set.Icc a₁ b₁ := fun y hy =>
        ⟨csInf_le (h_bdd p.1).1 hy, le_csSup (h_bdd p.1).2 hy⟩
      have hfin : MeasureTheory.volume (Set.Icc a₁ b₁) ≠ ⊤ := by simp
      have hle := ENNReal.toReal_mono hfin (MeasureTheory.measure_mono hsub)
      rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)] at hle
      exact hle
    have hh₂ : h q.1 ≤ b₂ - a₂ := by
      have hsub : Prod.mk q.1 ⁻¹' S ⊆ Set.Icc a₂ b₂ := fun y hy =>
        ⟨csInf_le (h_bdd q.1).1 hy, le_csSup (h_bdd q.1).2 hy⟩
      have hfin : MeasureTheory.volume (Set.Icc a₂ b₂) ≠ ⊤ := by simp
      have hle := ENNReal.toReal_mono hfin (MeasureTheory.measure_mono hsub)
      rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)] at hle
      exact hle
    have hy_diff : |p.2 - q.2| ≤ ((b₁ - a₁) + (b₂ - a₂)) / 2 := by
      have h1 : |p.2 - q.2| ≤ |p.2| + |q.2| := abs_sub _ _
      linarith
    have h_eps : ∀ ε > 0, (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 ≤ 1 + 4 * ε + 4 * ε ^ 2 := by
      intro ε hε
      obtain ⟨a₁', ha₁', ha₁_lt⟩ := Real.lt_sInf_add_pos hp_ne hε
      obtain ⟨b₁', hb₁', hb₁_lt⟩ := exists_lt_of_lt_csSup hp_ne (by linarith : b₁ - ε < sSup (Prod.mk p.1 ⁻¹' S))
      obtain ⟨a₂', ha₂', ha₂_lt⟩ := Real.lt_sInf_add_pos hq_ne hε
      obtain ⟨b₂', hb₂', hb₂_lt⟩ := exists_lt_of_lt_csSup hq_ne (by linarith : b₂ - ε < sSup (Prod.mk q.1 ⁻¹' S))
      have h_d1 : (p.1 - q.1) ^ 2 + (b₁' - a₂') ^ 2 ≤ 1 := hSdiam (p.1, b₁') hb₁' (q.1, a₂') ha₂'
      have h_d2 : (p.1 - q.1) ^ 2 + (b₂' - a₁') ^ 2 ≤ 1 := hSdiam (q.1, b₂') hb₂' (p.1, a₁') ha₁' |> fun h => by linarith
      have h_ineq1 : (b₁ - a₂) ≤ (b₁' - a₂') + 2 * ε := by linarith
      have h_ineq2 : (b₂ - a₁) ≤ (b₂' - a₁') + 2 * ε := by linarith
      have h_max : |p.2 - q.2| ≤ max |b₁' - a₂'| |b₂' - a₁'| + 2 * ε := by
        have h1 : ((b₁ - a₁) + (b₂ - a₂)) / 2 = ((b₁ - a₂) + (b₂ - a₁)) / 2 := by ring
        have h2 : (b₁ - a₂) ≤ |b₁' - a₂'| + 2 * ε := le_trans h_ineq1 (by linarith [le_abs_self (b₁' - a₂')])
        have h3 : (b₂ - a₁) ≤ |b₂' - a₁'| + 2 * ε := le_trans h_ineq2 (by linarith [le_abs_self (b₂' - a₁')])
        have h4 : ((b₁ - a₂) + (b₂ - a₁)) / 2 ≤ max |b₁' - a₂'| |b₂' - a₁'| + 2 * ε := by
          linarith [le_max_left |b₁' - a₂'| |b₂' - a₁'|, le_max_right |b₁' - a₂'| |b₂' - a₁'|]
        linarith
      have h_sq_max : (p.2 - q.2) ^ 2 ≤ (max |b₁' - a₂'| |b₂' - a₁'| + 2 * ε) ^ 2 := by
        rw [← sq_abs (p.2 - q.2)]
        nlinarith [abs_nonneg (p.2 - q.2)]
      have h_max_le : max |b₁' - a₂'| |b₂' - a₁'| ≤ 1 := by
        rw [max_le_iff]
        constructor
        · rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith⟩
        · rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith⟩
      have h_sq_1 : (p.1 - q.1) ^ 2 + (max |b₁' - a₂'| |b₂' - a₁'|) ^ 2 ≤ 1 := by
        rcases le_total |b₁' - a₂'| |b₂' - a₁'| with hle | hle
        · rw [max_eq_right hle, sq_abs]; exact h_d2
        · rw [max_eq_left hle, sq_abs]; exact h_d1
      nlinarith [sq_nonneg (max |b₁' - a₂'| |b₂' - a₁'|)]
    by_contra hgt
    push Not at hgt
    set Δ := (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 - 1
    have hΔ : 0 < Δ := sub_pos.mpr hgt
    set ε := min (Δ / 8) (1 / 2)
    have hε : 0 < ε := lt_min (by positivity) (by norm_num)
    have h1 := h_eps ε hε
    have h2 : 4 * ε + 4 * ε ^ 2 < Δ := by
      have hle1 : ε ≤ Δ / 8 := min_le_left _ _
      have hle2 : ε ≤ 1 / 2 := min_le_right _ _
      nlinarith
    linarith
  have hsymm : ∀ x y : ℝ, (x, y) ∈ S' ↔ (x, -y) ∈ S' := by
    intro x y
    simp only [Set.mem_setOf_eq, S', abs_neg]
  have hproj2 : MeasurableSet {y : ℝ | (Prod.mk y ⁻¹' (Prod.swap '' S')).Nonempty} := by
    let T := {y : ℝ | (Prod.mk y ⁻¹' (Prod.swap '' S')).Nonempty}
    change MeasurableSet T
    have hT_eq : T = {y : ℝ | ∃ x, (x, y) ∈ S'} := by
      ext y
      constructor
      · rintro ⟨x, ⟨a, ha, h⟩⟩
        obtain ⟨h1, h2⟩ := Prod.mk.inj h
        exact ⟨a.1, by simpa [← h1, ← h2] using ha⟩
      · rintro ⟨x, hx⟩
        exact ⟨x, (x, y), hx, rfl⟩
    have hT_symm : ∀ y₁ y₂ : ℝ, y₁ ∈ T → |y₂| ≤ |y₁| → y₂ ∈ T := by
      intro y₁ y₂ hy₁ hle
      rw [hT_eq] at hy₁ ⊢
      obtain ⟨x, hx_ne, hx_y1⟩ := hy₁
      exact ⟨x, hx_ne, hle.trans hx_y1⟩
    by_cases hTe : T.Nonempty
    · have hTbdd : BddAbove T := by
        obtain ⟨M', _, hM'⟩ := hbnd
        refine ⟨M', fun y hy => ?_⟩
        rw [hT_eq] at hy
        obtain ⟨x, hx⟩ := hy
        exact (abs_le.mp (hM' (x, y) hx).2).2
      set R₀ := sSup T
      have hR₀_nonneg : 0 ≤ R₀ := by
        obtain ⟨y, hy⟩ := hTe
        have hy0 : (0 : ℝ) ∈ T := hT_symm y 0 hy (by simp)
        exact le_csSup hTbdd hy0
      have hIoo : Set.Ioo (-R₀) R₀ ⊆ T := by
        intro y hy
        have habs : |y| < R₀ := abs_lt.mpr hy
        obtain ⟨y₁, hy₁, hy₁_gt⟩ := exists_lt_of_lt_csSup hTe habs
        exact hT_symm y₁ y hy₁ (le_of_lt (lt_of_lt_of_le hy₁_gt (le_abs_self y₁)))
      have hIcc : T ⊆ Set.Icc (-R₀) R₀ := by
        intro y hy
        rw [Set.mem_Icc, ← abs_le]
        have hy_neg : -y ∈ T := hT_symm y (-y) hy (by simp)
        exact abs_le.mpr ⟨by linarith [le_csSup hTbdd hy_neg], le_csSup hTbdd hy⟩
      have hT_decomp : T = Set.Ioo (-R₀) R₀ ∪ (T ∩ {-R₀, R₀}) := by
        ext y
        constructor
        · intro hy
          have h1 := hIcc hy
          rw [Set.mem_Icc] at h1
          rcases eq_or_lt_of_le h1.1 with rfl | hlt1
          · right; exact ⟨hy, Or.inl rfl⟩
          · rcases eq_or_lt_of_le h1.2 with rfl | hlt2
            · right; exact ⟨hy, Or.inr rfl⟩
            · left; exact ⟨hlt1, hlt2⟩
        · rintro (hy | ⟨hy, _⟩)
          · exact hIoo hy
          · exact hy
      rw [hT_decomp]
      exact measurableSet_Ioo.union
        (((by simp : ({-R₀, R₀} : Set ℝ).Finite).subset Set.inter_subset_right).measurableSet)
    · have : T = ∅ := Set.not_nonempty_iff_eq_empty.mp hTe
      rw [this]
      exact MeasurableSet.empty
  exact ⟨hS'_meas, hvol, hbnd, hdiam, hsymm, hproj2⟩

/-- Unit 48: PutnamBench.putnam_1967_a5 (Putnam 1967 A5). Prove exactly this statement; do not change it. -/
theorem proof (R : Set (EuclideanSpace ℝ (Fin 2)))
(hR : Convex ℝ R ∧ (MeasureTheory.volume R).toReal > Real.pi / 4)
: ∃ P ∈ R, ∃ Q ∈ R, dist P Q = 1 := by
  by_contra h_no
  push Not at h_no
  have hR_ne : R.Nonempty := by
    by_contra h_empty
    rw [Set.not_nonempty_iff_eq_empty.mp h_empty] at hR
    simp at hR
    linarith [Real.pi_pos]
  have hR_lt1 : ∀ P ∈ R, ∀ Q ∈ R, dist P Q < 1 := by
    intro P hP Q hQ
    by_contra hge
    push Not at hge
    have hgt : 1 < dist P Q := lt_of_le_of_ne hge (Ne.symm (h_no P hP Q hQ))
    let f : ℝ → ℝ := fun t => dist P ((1 - t) • P + t • Q)
    have hf_cont : Continuous f :=
      continuous_const.dist (((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const))
    have hf0 : f 0 = 0 := by simp [f]
    have hf1 : f 1 = dist P Q := by simp [f]
    have hmem : (1 : ℝ) ∈ Set.Icc (f 0) (f 1) := by rw [hf0, hf1]; exact ⟨by norm_num, hgt.le⟩
    obtain ⟨t, ht, hft⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hf_cont.continuousOn hmem
    have h_in : (1 - t) • P + t • Q ∈ R := hR.1 hP hQ (sub_nonneg.mpr ht.2) ht.1 (by ring)
    exact h_no P hP ((1 - t) • P + t • Q) h_in hft
  obtain ⟨P₀, hP₀⟩ := hR_ne
  let K : Set (EuclideanSpace ℝ (Fin 2)) := closure R
  have hK_closed : IsClosed K := isClosed_closure
  have hK_sub : K ⊆ Metric.closedBall P₀ 1 :=
    closure_minimal (fun Q hQ => Metric.mem_closedBall.mpr ((hR_lt1 Q hQ P₀ hP₀).le))
      Metric.isClosed_closedBall
  have hK_cpt : IsCompact K := (isCompact_closedBall P₀ 1).of_isClosed_subset hK_closed hK_sub
  have hK_diam : ∀ P ∈ K, ∀ Q ∈ K, dist P Q ≤ 1 := by
    have h1 : ∀ p ∈ R, ∀ Q ∈ K, dist p Q ≤ 1 := fun p hp =>
      closure_minimal (fun q hq => (hR_lt1 p hp q hq).le)
        (isClosed_le (continuous_const.dist continuous_id) continuous_const)
    intro P hP Q hQ
    exact closure_minimal (fun p hp => h1 p hp Q hQ)
      (isClosed_le (continuous_id.dist continuous_const) continuous_const) hP
  let e_meas : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  have he_mp : MeasureTheory.MeasurePreserving e_meas MeasureTheory.volume MeasureTheory.volume :=
    (MeasureTheory.volume_preserving_finTwoArrow ℝ).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))
  have he_cont : Continuous e_meas := by
    change Continuous (fun x : EuclideanSpace ℝ (Fin 2) => (x 0, x 1))
    exact (PiLp.continuous_apply 2 (fun _ => ℝ) 0).prodMk (PiLp.continuous_apply 2 (fun _ => ℝ) 1)
  let K₀ : Set (ℝ × ℝ) := e_meas '' K
  have hK₀_cpt : IsCompact K₀ := hK_cpt.image he_cont
  have hK₀_meas : MeasurableSet K₀ := hK₀_cpt.isClosed.measurableSet
  have hK₀_proj : MeasurableSet {x : ℝ | (Prod.mk x ⁻¹' K₀).Nonempty} := by
    have heq : {x : ℝ | (Prod.mk x ⁻¹' K₀).Nonempty} = Prod.fst '' K₀ := by
      ext x
      simp [Set.mem_image, Set.Nonempty]
    rw [heq]
    exact (hK₀_cpt.image continuous_fst).isClosed.measurableSet
  have hK₀_bnd : ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ K₀, |p.1| ≤ M ∧ |p.2| ≤ M := by
    obtain ⟨M, hM⟩ := hK₀_cpt.isBounded.subset_closedBall (0 : ℝ × ℝ)
    refine ⟨max M 0, le_max_right M 0, fun p hp => ?_⟩
    have hp' := Metric.mem_closedBall.mp (hM hp)
    rw [_root_.dist_zero_right, Prod.norm_def] at hp'
    have h1 := le_trans (le_max_left |p.1| |p.2|) hp'
    have h2 := le_trans (le_max_right |p.1| |p.2|) hp'
    exact ⟨h1.trans (le_max_left M 0), h2.trans (le_max_left M 0)⟩
  have hK₀_diam : ∀ p ∈ K₀, ∀ q ∈ K₀, (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 ≤ 1 := by
    rintro p ⟨P, hP, rfl⟩ q ⟨Q, hQ, rfl⟩
    have hd := hK_diam P hP Q hQ
    have hsq : dist P Q ^ 2 ≤ 1 := by nlinarith [dist_nonneg (x := P) (y := Q)]
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two] at hsq
    simpa [e_meas, MeasurableEquiv.finTwoArrow, Real.dist_eq, sq_abs] using hsq
  have hK₀_vol : MeasureTheory.volume K₀ = MeasureTheory.volume K := by
    rw [show K₀ = e_meas.symm ⁻¹' K from e_meas.image_eq_preimage_symm K]
    exact he_mp.symm.measure_preimage hK_closed.measurableSet.nullMeasurableSet
  -- First Steiner symmetrization (Y)
  obtain ⟨hK₁_meas, hK₁_vol, hK₁_bnd, hK₁_diam, hK₁_symm, hK₁_proj2⟩ :=
    steinerY_props K₀ hK₀_meas hK₀_bnd hK₀_proj hK₀_diam
  let K₁ : Set (ℝ × ℝ) :=
    {p | (Prod.mk p.1 ⁻¹' K₀).Nonempty ∧ |p.2| ≤ (MeasureTheory.volume (Prod.mk p.1 ⁻¹' K₀)).toReal / 2}
  let K₁_swap : Set (ℝ × ℝ) := Prod.swap '' K₁
  have h_swap_mp : MeasureTheory.MeasurePreserving Prod.swap
      (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ)) MeasureTheory.volume :=
    MeasureTheory.Measure.measurePreserving_swap
  have hK₁s_meas : MeasurableSet K₁_swap := by
    rw [show K₁_swap = Prod.swap ⁻¹' K₁ by ext ⟨x, y⟩; simp [K₁_swap]]
    exact hK₁_meas.preimage measurable_swap
  have hK₁s_vol : MeasureTheory.volume K₁_swap = MeasureTheory.volume K₁ := by
    rw [show K₁_swap = Prod.swap ⁻¹' K₁ by ext ⟨x, y⟩; simp [K₁_swap]]
    exact h_swap_mp.measure_preimage hK₁_meas.nullMeasurableSet
  have hK₁s_bnd : ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ K₁_swap, |p.1| ≤ M ∧ |p.2| ≤ M := by
    obtain ⟨M, hM0, hM⟩ := hK₁_bnd
    refine ⟨M, hM0, fun p ⟨q, hq, hpq⟩ => ?_⟩
    subst hpq
    exact ⟨(hM q hq).2, (hM q hq).1⟩
  have hK₁s_diam : ∀ p ∈ K₁_swap, ∀ q ∈ K₁_swap, (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 ≤ 1 := by
    rintro p ⟨p', hp', rfl⟩ q ⟨q', hq', rfl⟩
    have := hK₁_diam p' hp' q' hq'
    simp only [Prod.fst_swap, Prod.snd_swap]
    linarith
  -- Second Steiner symmetrization (X via swap)
  obtain ⟨hK₂'_meas, hK₂'_vol, _, hK₂'_diam, hK₂'_symm, _⟩ :=
    steinerY_props K₁_swap hK₁s_meas hK₁s_bnd hK₁_proj2 hK₁s_diam
  let K₂' : Set (ℝ × ℝ) :=
    {p | (Prod.mk p.1 ⁻¹' K₁_swap).Nonempty ∧ |p.2| ≤ (MeasureTheory.volume (Prod.mk p.1 ⁻¹' K₁_swap)).toReal / 2}
  let K₂ : Set (ℝ × ℝ) := Prod.swap '' K₂'
  have hK₂_vol : MeasureTheory.volume K₂ = MeasureTheory.volume K₂' := by
    rw [show K₂ = Prod.swap ⁻¹' K₂' by ext ⟨x, y⟩; simp [K₂]]
    exact h_swap_mp.measure_preimage hK₂'_meas.nullMeasurableSet
  have hK₂_symm : ∀ p ∈ K₂, (-p.1, -p.2) ∈ K₂ := by
    rintro ⟨x, y⟩ hxy
    have hxy' : (y, x) ∈ K₂' := by simpa [K₂] using hxy
    have hyx' : (y, -x) ∈ K₂' := (hK₂'_symm y x).mp hxy'
    have h_slice_eq : Prod.mk (-y) ⁻¹' K₁_swap = Prod.mk y ⁻¹' K₁_swap := by
      ext z
      simp only [Set.mem_preimage, K₁_swap, Set.mem_image, Prod.exists, Prod.swap_prod_mk]
      constructor
      · rintro ⟨a, b, hab, h⟩
        obtain ⟨h1, h2⟩ := Prod.mk.inj h
        exact ⟨a, -b, (hK₁_symm a b).mp hab, Prod.ext (by linarith) h2⟩
      · rintro ⟨a, b, hab, h⟩
        obtain ⟨h1, h2⟩ := Prod.mk.inj h
        exact ⟨a, -b, (hK₁_symm a b).mp hab, Prod.ext (by linarith) h2⟩
    have h_neg : (-y, -x) ∈ K₂' := by
      change (Prod.mk (-y) ⁻¹' K₁_swap).Nonempty ∧
        |-x| ≤ (MeasureTheory.volume (Prod.mk (-y) ⁻¹' K₁_swap)).toReal / 2
      rw [h_slice_eq]
      exact hyx'
    simpa [K₂] using h_neg
  have hK₂_sub : e_meas.symm '' K₂ ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2) := by
    rintro _ ⟨⟨x, y⟩, hxy, rfl⟩
    have hneg := hK₂_symm (x, y) hxy
    have hxy' : (y, x) ∈ K₂' := by simpa [K₂] using hxy
    have hneg' : (-y, -x) ∈ K₂' := by simpa [K₂] using hneg
    have hd := hK₂'_diam (y, x) hxy' (-y, -x) hneg'
    have hsq : x ^ 2 + y ^ 2 ≤ (1 / 2) ^ 2 := by nlinarith
    rw [Metric.mem_closedBall, _root_.dist_zero_right, ← Real.sqrt_sq (norm_nonneg _),
      EuclideanSpace.norm_sq_eq]
    refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, e_meas]
    simpa [MeasurableEquiv.finTwoArrow] using hsq
  have hvol_le : MeasureTheory.volume R ≤
      MeasureTheory.volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2)) := by
    calc MeasureTheory.volume R ≤ MeasureTheory.volume K := MeasureTheory.measure_mono subset_closure
      _ = MeasureTheory.volume K₀ := hK₀_vol.symm
      _ = MeasureTheory.volume K₁ := hK₁_vol.symm
      _ = MeasureTheory.volume K₁_swap := hK₁s_vol.symm
      _ = MeasureTheory.volume K₂' := hK₂'_vol.symm
      _ = MeasureTheory.volume K₂ := hK₂_vol.symm
      _ = MeasureTheory.volume (e_meas.symm '' K₂) := by
          rw [show e_meas.symm '' K₂ = e_meas ⁻¹' K₂ from e_meas.symm.image_eq_preimage_symm K₂]
          exact (he_mp.measure_preimage (by
            rw [show K₂ = Prod.swap ⁻¹' K₂' by ext ⟨x, y⟩; simp [K₂]]
            exact (hK₂'_meas.preimage measurable_swap).nullMeasurableSet)).symm
      _ ≤ MeasureTheory.volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2)) :=
          MeasureTheory.measure_mono hK₂_sub
  have hball_vol : MeasureTheory.volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2)) =
      ENNReal.ofReal (Real.pi / 4) := by
    rw [EuclideanSpace.volume_closedBall]
    norm_num [Real.Gamma_two]
    rw [← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt Real.pi_pos.le,
      ← ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1
    ring
  rw [hball_vol] at hvol_le
  have htoReal : (MeasureTheory.volume R).toReal ≤ Real.pi / 4 := by
    have h1 := ENNReal.toReal_mono (by simp) hvol_le
    rwa [ENNReal.toReal_ofReal (by positivity)] at h1
  linarith [hR.2]

end Thsis.Unit48

