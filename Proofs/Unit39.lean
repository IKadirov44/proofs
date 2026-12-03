import Statements.PutnamBench.Putnam1966B1

open Topology
open PutnamBench

namespace Thsis.Unit39

private lemma interior_of_openSegments
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK_conv : Convex ℝ K)
    {U₁ V₁ U₂ V₂ P : EuclideanSpace ℝ (Fin 2)}
    (hU₁ : U₁ ∈ K) (hV₁ : V₁ ∈ K) (hU₂ : U₂ ∈ K) (hV₂ : V₂ ∈ K)
    (hP₁ : P ∈ openSegment ℝ U₁ V₁) (hP₂ : P ∈ openSegment ℝ U₂ V₂)
    (hdet : (V₁ 0 - U₁ 0) * (V₂ 1 - U₂ 1) - (V₁ 1 - U₁ 1) * (V₂ 0 - U₂ 0) ≠ 0) :
    P ∈ interior K := by
  rcases hP₁ with ⟨a₁, b₁, ha₁, hb₁, hab₁, hP₁_eq⟩
  rcases hP₂ with ⟨a₂, b₂, ha₂, hb₂, hab₂, hP₂_eq⟩
  set v0 : ℝ := V₁ 0 - U₁ 0
  set v1 : ℝ := V₁ 1 - U₁ 1
  set w0 : ℝ := V₂ 0 - U₂ 0
  set w1 : ℝ := V₂ 1 - U₂ 1
  set det : ℝ := v0 * w1 - v1 * w0
  have hdet_pos : 0 < |det| := abs_pos.mpr hdet
  set m : ℝ := min (min a₁ b₁) (min a₂ b₂)
  have hm_pos : 0 < m := lt_min (lt_min ha₁ hb₁) (lt_min ha₂ hb₂)
  set M : ℝ := |w1| + |w0| + |v1| + |v0| + 1
  have hM_pos : 0 < M := by dsimp [M]; positivity
  set δ : ℝ := (m * |det|) / (2 * M)
  have hδ_pos : 0 < δ := div_pos (mul_pos hm_pos hdet_pos) (by linarith)
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  refine ⟨δ, hδ_pos, fun Z hZ => ?_⟩
  rw [Metric.mem_ball] at hZ
  have hZ0 : |Z 0 - P 0| < δ := by
    have h1 : |Z 0 - P 0| ≤ dist Z P := by
      rw [← Real.dist_eq]
      exact PiLp.dist_apply_le Z P 0
    linarith
  have hZ1 : |Z 1 - P 1| < δ := by
    have h1 : |Z 1 - P 1| ≤ dist Z P := by
      rw [← Real.dist_eq]
      exact PiLp.dist_apply_le Z P 1
    linarith
  set dx : ℝ := Z 0 - P 0
  set dy : ℝ := Z 1 - P 1
  set α : ℝ := (dx * w1 - dy * w0) / det
  set β : ℝ := (v0 * dy - v1 * dx) / det
  have hα_le : |α| ≤ m / 2 := by
    dsimp [α]
    rw [abs_div, div_le_iff₀ hdet_pos]
    have hnum : |dx * w1 - dy * w0| ≤ δ * (|w1| + |w0|) := by
      calc |dx * w1 - dy * w0| ≤ |dx * w1| + |dy * w0| := abs_sub _ _
        _ = |dx| * |w1| + |dy| * |w0| := by rw [abs_mul, abs_mul]
        _ ≤ δ * |w1| + δ * |w0| := by gcongr
        _ = δ * (|w1| + |w0|) := by ring
    have hM_ge : |w1| + |w0| ≤ M := by dsimp [M]; linarith [abs_nonneg v1, abs_nonneg v0]
    have hδM : δ * M = m * |det| / 2 := by
      dsimp [δ]
      have hM_ne : M ≠ 0 := ne_of_gt hM_pos
      field_simp [hM_ne]
    nlinarith
  have hβ_le : |β| ≤ m / 2 := by
    dsimp [β]
    rw [abs_div, div_le_iff₀ hdet_pos]
    have hnum : |v0 * dy - v1 * dx| ≤ δ * (|v0| + |v1|) := by
      calc |v0 * dy - v1 * dx| ≤ |v0 * dy| + |v1 * dx| := abs_sub _ _
        _ = |v0| * |dy| + |v1| * |dx| := by rw [abs_mul, abs_mul]
        _ ≤ |v0| * δ + |v1| * δ := by gcongr
        _ = δ * (|v0| + |v1|) := by ring
    have hM_ge : |v0| + |v1| ≤ M := by dsimp [M]; linarith [abs_nonneg w1, abs_nonneg w0]
    have hδM : δ * M = m * |det| / 2 := by
      dsimp [δ]
      have hM_ne : M ≠ 0 := ne_of_gt hM_pos
      field_simp [hM_ne]
    nlinarith
  have hm1 : m ≤ a₁ := le_trans (min_le_left _ _) (min_le_left _ _)
  have hm2 : m ≤ b₁ := le_trans (min_le_left _ _) (min_le_right _ _)
  have hm3 : m ≤ a₂ := le_trans (min_le_right _ _) (min_le_left _ _)
  have hm4 : m ≤ b₂ := le_trans (min_le_right _ _) (min_le_right _ _)
  have hα_bd := abs_le.mp hα_le
  have hβ_bd := abs_le.mp hβ_le
  set q₁ : EuclideanSpace ℝ (Fin 2) := (a₁ - 2 * α) • U₁ + (b₁ + 2 * α) • V₁
  set q₂ : EuclideanSpace ℝ (Fin 2) := (a₂ - 2 * β) • U₂ + (b₂ + 2 * β) • V₂
  have hq₁_mem : q₁ ∈ K := hK_conv hU₁ hV₁ (by linarith) (by linarith) (by linarith)
  have hq₂_mem : q₂ ∈ K := hK_conv hU₂ hV₂ (by linarith) (by linarith) (by linarith)
  have hZ_eq : Z = (1 / 2 : ℝ) • q₁ + (1 / 2 : ℝ) • q₂ := by
    have hdx : α * v0 + β * w0 = dx := by
      dsimp [α, β]
      field_simp [hdet]
      dsimp [det]
      ring
    have hdy : α * v1 + β * w1 = dy := by
      dsimp [α, β]
      field_simp [hdet]
      dsimp [det]
      ring
    have hP₁0 : a₁ * U₁ 0 + b₁ * V₁ 0 = P 0 := by
      have := congrArg (fun X : EuclideanSpace ℝ (Fin 2) => X 0) hP₁_eq
      simpa using this
    have hP₁1 : a₁ * U₁ 1 + b₁ * V₁ 1 = P 1 := by
      have := congrArg (fun X : EuclideanSpace ℝ (Fin 2) => X 1) hP₁_eq
      simpa using this
    have hP₂0 : a₂ * U₂ 0 + b₂ * V₂ 0 = P 0 := by
      have := congrArg (fun X : EuclideanSpace ℝ (Fin 2) => X 0) hP₂_eq
      simpa using this
    have hP₂1 : a₂ * U₂ 1 + b₂ * V₂ 1 = P 1 := by
      have := congrArg (fun X : EuclideanSpace ℝ (Fin 2) => X 1) hP₂_eq
      simpa using this
    ext i
    fin_cases i
    · change Z 0 = (1 / 2 : ℝ) * ((a₁ - 2 * α) * U₁ 0 + (b₁ + 2 * α) * V₁ 0) +
          (1 / 2 : ℝ) * ((a₂ - 2 * β) * U₂ 0 + (b₂ + 2 * β) * V₂ 0)
      dsimp [dx, v0, w0] at hdx
      linarith
    · change Z 1 = (1 / 2 : ℝ) * ((a₁ - 2 * α) * U₁ 1 + (b₁ + 2 * α) * V₁ 1) +
          (1 / 2 : ℝ) * ((a₂ - 2 * β) * U₂ 1 + (b₂ + 2 * β) * V₂ 1)
      dsimp [dy, v1, w1] at hdy
      linarith
  rw [hZ_eq]
  exact hK_conv hq₁_mem hq₂_mem (by norm_num) (by norm_num) (by norm_num)

private lemma crossing_le_two
    (n : ℕ) (hn : n ≥ 3) [NeZero n]
    (L : ZMod n → EuclideanSpace ℝ (Fin 2))
    (hnoncol : ∀ i j k : ZMod n, i ≠ j ∧ j ≠ k ∧ k ≠ i → ¬Collinear ℝ {L i, L j, L k})
    (hconvex : ∀ i : ZMod n, segment ℝ (L i) (L (i + 1)) ∩ interior (convexHull ℝ {L j | j : ZMod n}) = ∅)
    (c : Fin 2) (x : ℝ) :
    (Finset.univ.filter (fun i : ZMod n =>
      min (L i c) (L (i + 1) c) < x ∧ x < max (L i c) (L (i + 1) c))).card ≤ 2 := by
  haveI : Fact (1 < n) := ⟨by omega⟩
  let K : Set (EuclideanSpace ℝ (Fin 2)) := convexHull ℝ {L j | j : ZMod n}
  have hK_conv : Convex ℝ K := convex_convexHull ℝ _
  have hL_mem_K : ∀ i : ZMod n, L i ∈ K := fun i => subset_convexHull ℝ _ ⟨i, rfl⟩
  set S_cr : Finset (ZMod n) := Finset.univ.filter (fun i : ZMod n =>
    min (L i c) (L (i + 1) c) < x ∧ x < max (L i c) (L (i + 1) c))
  by_contra hgt
  have hcard3 : 3 ≤ S_cr.card := by omega
  obtain ⟨i₁, hi₁, i₂, hi₂, i₃, hi₃, h12, h13, h23⟩ :
      ∃ i₁ ∈ S_cr, ∃ i₂ ∈ S_cr, ∃ i₃ ∈ S_cr, i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₂ ≠ i₃ := by
    obtain ⟨i₁, hi₁⟩ := Finset.card_pos.mp (by omega : 0 < S_cr.card)
    have hcard2 : 0 < (S_cr.erase i₁).card := by rw [Finset.card_erase_of_mem hi₁]; omega
    obtain ⟨i₂, hi₂'⟩ := Finset.card_pos.mp hcard2
    have h21 : i₂ ≠ i₁ := (Finset.mem_erase.mp hi₂').1
    have hi₂ : i₂ ∈ S_cr := (Finset.mem_erase.mp hi₂').2
    have hcard1 : 0 < ((S_cr.erase i₁).erase i₂).card := by
      rw [Finset.card_erase_of_mem hi₂', Finset.card_erase_of_mem hi₁]; omega
    obtain ⟨i₃, hi₃'⟩ := Finset.card_pos.mp hcard1
    have h32 : i₃ ≠ i₂ := (Finset.mem_erase.mp hi₃').1
    have hi₃'' : i₃ ∈ S_cr.erase i₁ := (Finset.mem_erase.mp hi₃').2
    have h31 : i₃ ≠ i₁ := (Finset.mem_erase.mp hi₃'').1
    have hi₃ : i₃ ∈ S_cr := (Finset.mem_erase.mp hi₃'').2
    exact ⟨i₁, hi₁, i₂, hi₂, i₃, hi₃, h21.symm, h31.symm, h32.symm⟩
  have hpt : ∀ i ∈ S_cr, ∃ P : EuclideanSpace ℝ (Fin 2), P ∈ openSegment ℝ (L i) (L (i + 1)) ∧ P c = x := by
    intro i hi
    have hbd := (Finset.mem_filter.mp hi).2
    have hdiff_ne : L (i + 1) c - L i c ≠ 0 := by
      intro h0
      have heq : L (i + 1) c = L i c := sub_eq_zero.mp h0
      rw [heq, min_self, max_self] at hbd
      linarith
    set t : ℝ := (x - L i c) / (L (i + 1) c - L i c)
    have ht0 : 0 < t := by
      dsimp [t]
      rcases lt_or_gt_of_ne hdiff_ne with hlt | hgt
      · apply div_pos_of_neg_of_neg _ hlt
        rw [max_eq_left (by linarith)] at hbd
        linarith [hbd.2]
      · apply div_pos _ hgt
        rw [min_eq_left (by linarith)] at hbd
        linarith [hbd.1]
    have ht1 : t < 1 := by
      dsimp [t]
      rcases lt_or_gt_of_ne hdiff_ne with hlt | hgt
      · rw [div_lt_one_of_neg hlt]
        rw [min_eq_right (by linarith)] at hbd
        linarith [hbd.1]
      · rw [div_lt_one hgt]
        rw [max_eq_right (by linarith)] at hbd
        linarith [hbd.2]
    refine ⟨(1 - t) • L i + t • L (i + 1), ⟨1 - t, t, by linarith, ht0, by ring, rfl⟩, ?_⟩
    change (1 - t) * L i c + t * L (i + 1) c = x
    dsimp [t]
    field_simp [hdiff_ne]
    ring
  have hdisj_pt : ∀ a b : ZMod n, a ∈ S_cr → b ∈ S_cr → a ≠ b →
      ∀ P : EuclideanSpace ℝ (Fin 2),
      P ∈ openSegment ℝ (L a) (L (a + 1)) → P ∈ openSegment ℝ (L b) (L (b + 1)) → False := by
    intro a b ha hb hab P hPa hPb
    have hdet_ne : (L (a + 1) 0 - L a 0) * (L (b + 1) 1 - L b 1) -
        (L (a + 1) 1 - L a 1) * (L (b + 1) 0 - L b 0) ≠ 0 := by
      intro hdet0
      have h1_ne_0 : (1 : ZMod n) ≠ 0 := by
        intro h10
        have hval : ZMod.val (1 : ZMod n) = 0 := by rw [h10]; simp
        rw [ZMod.val_one] at hval
        omega
      have ha_ne : a ≠ a + 1 := by
        intro h
        apply h1_ne_0
        have := congrArg (· - a) h
        simpa using this.symm
      have hthree : ∃ k : ZMod n, (k = b ∨ k = b + 1) ∧ k ≠ a ∧ k ≠ a + 1 := by
        by_cases hba1 : b = a + 1
        · refine ⟨b + 1, Or.inr rfl, ?_, ?_⟩
          · intro h
            have h20 : ((2 : ℕ) : ZMod n) = 0 := by
              have : (a + 1) + 1 = a := by rwa [← hba1]
              have hsub := congrArg (· - a) this
              simpa [add_assoc, one_add_one_eq_two] using hsub
            have hdvd : n ∣ 2 := (ZMod.natCast_eq_zero_iff 2 n).mp h20
            have hle2 : n ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
            omega
          · intro h
            apply h1_ne_0
            rw [← hba1] at h
            have hsub := congrArg (· - b) h
            simp at hsub
        · exact ⟨b, Or.inl rfl, hab.symm, hba1⟩
      rcases hthree with ⟨k, hk_or, hka, hka1⟩
      apply hnoncol a (a + 1) k ⟨ha_ne, hka1.symm, hka⟩
      rw [collinear_iff_of_mem (p₀ := L a) (by simp)]
      refine ⟨L (a + 1) - L a, ?_⟩
      have hbd_a := (Finset.mem_filter.mp ha).2
      have hva_ne : L (a + 1) c - L a c ≠ 0 := by
        intro h0
        have heq : L (a + 1) c = L a c := sub_eq_zero.mp h0
        rw [heq, min_self, max_self] at hbd_a
        linarith
      have hsq_pos : (L (a + 1) 0 - L a 0) ^ 2 + (L (a + 1) 1 - L a 1) ^ 2 ≠ 0 := by
        intro h0
        have h00 : L (a + 1) 0 - L a 0 = 0 := by nlinarith
        have h01 : L (a + 1) 1 - L a 1 = 0 := by nlinarith
        fin_cases c
        · exact hva_ne h00
        · exact hva_ne h01
      have hcol_of_perp : ∀ X : EuclideanSpace ℝ (Fin 2),
          (X 0 - L a 0) * (L (a + 1) 1 - L a 1) - (X 1 - L a 1) * (L (a + 1) 0 - L a 0) = 0 →
          ∃ r : ℝ, X = r • (L (a + 1) - L a) + L a := by
        intro X hperp
        set v0 := L (a + 1) 0 - L a 0
        set v1 := L (a + 1) 1 - L a 1
        refine ⟨((X 0 - L a 0) * v0 + (X 1 - L a 1) * v1) / (v0 ^ 2 + v1 ^ 2), ?_⟩
        ext idx
        fin_cases idx
        · change X 0 = (((X 0 - L a 0) * v0 + (X 1 - L a 1) * v1) / (v0 ^ 2 + v1 ^ 2)) * v0 + L a 0
          field_simp [hsq_pos]
          linear_combination v1 * hperp
        · change X 1 = (((X 0 - L a 0) * v0 + (X 1 - L a 1) * v1) / (v0 ^ 2 + v1 ^ 2)) * v1 + L a 1
          field_simp [hsq_pos]
          linear_combination -v0 * hperp
      rcases hPa with ⟨sa, ta, _, _, hsata, hP_a⟩
      rcases hPb with ⟨sb, tb, _, _, hsbtb, hP_b⟩
      have hP_a0 : P 0 = sa * L a 0 + ta * L (a + 1) 0 := by
        have := congrArg (fun X : EuclideanSpace ℝ (Fin 2) => X 0) hP_a; simpa using this.symm
      have hP_a1 : P 1 = sa * L a 1 + ta * L (a + 1) 1 := by
        have := congrArg (fun X : EuclideanSpace ℝ (Fin 2) => X 1) hP_a; simpa using this.symm
      have hP_b0 : P 0 = sb * L b 0 + tb * L (b + 1) 0 := by
        have := congrArg (fun X : EuclideanSpace ℝ (Fin 2) => X 0) hP_b; simpa using this.symm
      have hP_b1 : P 1 = sb * L b 1 + tb * L (b + 1) 1 := by
        have := congrArg (fun X : EuclideanSpace ℝ (Fin 2) => X 1) hP_b; simpa using this.symm
      have hP_perp : (P 0 - L a 0) * (L (a + 1) 1 - L a 1) - (P 1 - L a 1) * (L (a + 1) 0 - L a 0) = 0 := by
        rw [hP_a0, hP_a1]
        linear_combination (L a 0 * (L (a + 1) 1 - L a 1) - L a 1 * (L (a + 1) 0 - L a 0)) * hsata
      have hLb_perp : (L b 0 - L a 0) * (L (a + 1) 1 - L a 1) - (L b 1 - L a 1) * (L (a + 1) 0 - L a 0) = 0 := by
        rw [hP_b0, hP_b1] at hP_perp
        linear_combination hP_perp + tb * hdet0 -
          (L b 0 * (L (a + 1) 1 - L a 1) - L b 1 * (L (a + 1) 0 - L a 0)) * hsbtb
      have hLb1_perp : (L (b + 1) 0 - L a 0) * (L (a + 1) 1 - L a 1) - (L (b + 1) 1 - L a 1) * (L (a + 1) 0 - L a 0) = 0 := by
        linear_combination hLb_perp - hdet0
      intro X hX
      rcases hX with rfl | rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
      · rcases hk_or with hkb | hkb <;> rw [hkb]
        · exact hcol_of_perp (L b) hLb_perp
        · exact hcol_of_perp (L (b + 1)) hLb1_perp
    have hPin : P ∈ interior K :=
      interior_of_openSegments hK_conv
        (hL_mem_K a) (hL_mem_K (a + 1)) (hL_mem_K b) (hL_mem_K (b + 1)) hPa hPb hdet_ne
    have hmem : P ∈ segment ℝ (L a) (L (a + 1)) ∩ interior K :=
      ⟨openSegment_subset_segment ℝ _ _ hPa, hPin⟩
    rw [hconvex a] at hmem
    exact hmem
  obtain ⟨P₁, hP₁_seg, hP₁_c⟩ := hpt i₁ hi₁
  obtain ⟨P₂, hP₂_seg, hP₂_c⟩ := hpt i₂ hi₂
  obtain ⟨P₃, hP₃_seg, hP₃_c⟩ := hpt i₃ hi₃
  let c' : Fin 2 := 1 - c
  have hP_ne : ∀ (a b : ZMod n) (Pa Pb : EuclideanSpace ℝ (Fin 2)),
      a ∈ S_cr → b ∈ S_cr → a ≠ b →
      Pa ∈ openSegment ℝ (L a) (L (a + 1)) → Pb ∈ openSegment ℝ (L b) (L (b + 1)) →
      Pa c = x → Pb c = x → Pa c' ≠ Pb c' := by
    intro a b Pa Pb ha hb hab hPa hPb hPac hPbc heq
    apply hdisj_pt a b ha hb hab Pa hPa
    have hEq : Pa = Pb := by
      ext idx
      fin_cases c <;> fin_cases idx
      · exact hPac.trans hPbc.symm
      · exact heq
      · exact heq
      · exact hPac.trans hPbc.symm
    rwa [hEq]
  have hmid_contra : ∀ (a b d : ZMod n) (Pa Pb Pd : EuclideanSpace ℝ (Fin 2)),
      b ∈ S_cr →
      Pa ∈ openSegment ℝ (L a) (L (a + 1)) →
      Pb ∈ openSegment ℝ (L b) (L (b + 1)) →
      Pd ∈ openSegment ℝ (L d) (L (d + 1)) →
      Pa c = x → Pb c = x → Pd c = x →
      Pa c' < Pb c' → Pb c' < Pd c' → False := by
    intro a b d Pa Pb Pd hb hPa hPb hPd hPac hPbc hPdc hlt1 hlt2
    have hPa_K : Pa ∈ K := hK_conv.segment_subset (hL_mem_K a) (hL_mem_K (a + 1)) (openSegment_subset_segment ℝ _ _ hPa)
    have hPd_K : Pd ∈ K := hK_conv.segment_subset (hL_mem_K d) (hL_mem_K (d + 1)) (openSegment_subset_segment ℝ _ _ hPd)
    have hPb_ad : Pb ∈ openSegment ℝ Pa Pd := by
      set t : ℝ := (Pb c' - Pa c') / (Pd c' - Pa c')
      have hden : 0 < Pd c' - Pa c' := by linarith
      have ht0 : 0 < t := div_pos (by linarith) hden
      have ht1 : t < 1 := by dsimp [t]; rw [div_lt_one hden]; linarith
      refine ⟨1 - t, t, by linarith, ht0, by ring, ?_⟩
      ext idx
      fin_cases c <;> fin_cases idx
      · change (1 - t) * Pa 0 + t * Pd 0 = Pb 0
        change Pa 0 = x at hPac; change Pb 0 = x at hPbc; change Pd 0 = x at hPdc
        rw [hPac, hPbc, hPdc]; ring
      · change (1 - t) * Pa 1 + t * Pd 1 = Pb 1
        change 0 < Pd 1 - Pa 1 at hden
        have ht_eq : t = (Pb 1 - Pa 1) / (Pd 1 - Pa 1) := rfl
        rw [ht_eq]; field_simp [ne_of_gt hden]; ring
      · change (1 - t) * Pa 0 + t * Pd 0 = Pb 0
        change 0 < Pd 0 - Pa 0 at hden
        have ht_eq : t = (Pb 0 - Pa 0) / (Pd 0 - Pa 0) := rfl
        rw [ht_eq]; field_simp [ne_of_gt hden]; ring
      · change (1 - t) * Pa 1 + t * Pd 1 = Pb 1
        change Pa 1 = x at hPac; change Pb 1 = x at hPbc; change Pd 1 = x at hPdc
        rw [hPac, hPbc, hPdc]; ring
    have hdet_ne : (L (b + 1) 0 - L b 0) * (Pd 1 - Pa 1) - (L (b + 1) 1 - L b 1) * (Pd 0 - Pa 0) ≠ 0 := by
      have hbd_b := (Finset.mem_filter.mp hb).2
      have hvb_ne : L (b + 1) c - L b c ≠ 0 := by
        intro h0
        have heq : L (b + 1) c = L b c := sub_eq_zero.mp h0
        rw [heq, min_self, max_self] at hbd_b
        linarith
      have hy_ne : Pd c' - Pa c' ≠ 0 := by linarith
      fin_cases c
      · change Pa 0 = x at hPac; change Pd 0 = x at hPdc
        change L (b + 1) 0 - L b 0 ≠ 0 at hvb_ne
        change Pd 1 - Pa 1 ≠ 0 at hy_ne
        rw [hPac, hPdc, sub_self, mul_zero, sub_zero]
        exact mul_ne_zero hvb_ne hy_ne
      · change Pa 1 = x at hPac; change Pd 1 = x at hPdc
        change L (b + 1) 1 - L b 1 ≠ 0 at hvb_ne
        change Pd 0 - Pa 0 ≠ 0 at hy_ne
        rw [hPac, hPdc, sub_self, mul_zero, zero_sub, neg_ne_zero]
        exact mul_ne_zero hvb_ne hy_ne
    have hPin : Pb ∈ interior K :=
      interior_of_openSegments hK_conv (hL_mem_K b) (hL_mem_K (b + 1)) hPa_K hPd_K hPb hPb_ad hdet_ne
    have hmem : Pb ∈ segment ℝ (L b) (L (b + 1)) ∩ interior K :=
      ⟨openSegment_subset_segment ℝ _ _ hPb, hPin⟩
    rw [hconvex b] at hmem
    exact hmem
  have hy12 : P₁ c' ≠ P₂ c' := hP_ne i₁ i₂ P₁ P₂ hi₁ hi₂ h12 hP₁_seg hP₂_seg hP₁_c hP₂_c
  have hy13 : P₁ c' ≠ P₃ c' := hP_ne i₁ i₃ P₁ P₃ hi₁ hi₃ h13 hP₁_seg hP₃_seg hP₁_c hP₃_c
  have hy23 : P₂ c' ≠ P₃ c' := hP_ne i₂ i₃ P₂ P₃ hi₂ hi₃ h23 hP₂_seg hP₃_seg hP₂_c hP₃_c
  rcases lt_or_gt_of_ne hy12 with h12' | h21'
  · rcases lt_or_gt_of_ne hy23 with h23' | h32'
    · exact hmid_contra i₁ i₂ i₃ P₁ P₂ P₃ hi₂ hP₁_seg hP₂_seg hP₃_seg hP₁_c hP₂_c hP₃_c h12' h23'
    · rcases lt_or_gt_of_ne hy13 with h13' | h31'
      · exact hmid_contra i₁ i₃ i₂ P₁ P₃ P₂ hi₃ hP₁_seg hP₃_seg hP₂_seg hP₁_c hP₃_c hP₂_c h13' h32'
      · exact hmid_contra i₃ i₁ i₂ P₃ P₁ P₂ hi₁ hP₃_seg hP₁_seg hP₂_seg hP₃_c hP₁_c hP₂_c h31' h12'
  · rcases lt_or_gt_of_ne hy13 with h13' | h31'
    · exact hmid_contra i₂ i₁ i₃ P₂ P₁ P₃ hi₁ hP₂_seg hP₁_seg hP₃_seg hP₂_c hP₁_c hP₃_c h21' h13'
    · rcases lt_or_gt_of_ne hy23 with h23' | h32'
      · exact hmid_contra i₂ i₃ i₁ P₂ P₃ P₁ hi₃ hP₂_seg hP₃_seg hP₁_seg hP₂_c hP₃_c hP₁_c h23' h31'
      · exact hmid_contra i₃ i₂ i₁ P₃ P₂ P₁ hi₂ hP₃_seg hP₂_seg hP₁_seg hP₃_c hP₂_c hP₁_c h32' h21'

private lemma variation_le_two
    (n : ℕ) [NeZero n]
    (L : ZMod n → EuclideanSpace ℝ (Fin 2))
    (hsq : ∀ i : ZMod n, L i 0 ∈ Set.Icc 0 1 ∧ L i 1 ∈ Set.Icc 0 1)
    (c : Fin 2)
    (hcross : ∀ x : ℝ, (Finset.univ.filter (fun i : ZMod n =>
      min (L i c) (L (i + 1) c) < x ∧ x < max (L i c) (L (i + 1) c))).card ≤ 2) :
    ∑ i : ZMod n, |L (i + 1) c - L i c| ≤ 2 := by
  let T : Finset ℝ := insert 0 (insert 1 (Finset.univ.image (fun i : ZMod n => L i c)))
  have h0T : (0 : ℝ) ∈ T := Finset.mem_insert_self _ _
  have h1T : (1 : ℝ) ∈ T := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hLT : ∀ i : ZMod n, L i c ∈ T := fun i =>
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have hT_card_ge2 : 2 ≤ T.card := by
    have hsub : ({0, 1} : Finset ℝ) ⊆ T := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact h0T
      · exact h1T
    have hcard : ({0, 1} : Finset ℝ).card = 2 := by norm_num
    exact hcard ▸ Finset.card_le_card hsub
  let e : Fin T.card ↪o ℝ := T.orderEmbOfFin rfl
  have he_mem : ∀ k : Fin T.card, e k ∈ T := fun k => T.orderEmbOfFin_mem rfl k
  have he_range : ∀ x ∈ T, ∃ k : Fin T.card, e k = x := by
    intro x hx
    have : x ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hx
    exact this
  have hT_Icc : ∀ x ∈ T, 0 ≤ x ∧ x ≤ 1 := by
    intro x hx
    simp only [T, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hx
    rcases hx with rfl | rfl | ⟨i, rfl⟩
    · exact ⟨le_rfl, by norm_num⟩
    · exact ⟨by norm_num, le_rfl⟩
    · fin_cases c
      · exact (hsq i).1
      · exact (hsq i).2
  have he0 : e ⟨0, by omega⟩ = 0 := by
    obtain ⟨k, hk⟩ := he_range 0 h0T
    have hle1 : e ⟨0, by omega⟩ ≤ e k := e.monotone (by simp [Fin.le_def])
    have hle2 : 0 ≤ e ⟨0, by omega⟩ := (hT_Icc _ (he_mem _)).1
    linarith
  have helast : e ⟨T.card - 1, by omega⟩ = 1 := by
    obtain ⟨k, hk⟩ := he_range 1 h1T
    have hle1 : e k ≤ e ⟨T.card - 1, by omega⟩ := e.monotone (by simp [Fin.le_def]; omega)
    have hle2 : e ⟨T.card - 1, by omega⟩ ≤ 1 := (hT_Icc _ (he_mem _)).2
    linarith
  let m : ℕ := T.card - 1
  let seg_len : Fin m → ℝ := fun k => e ⟨k.1 + 1, by omega⟩ - e ⟨k.1, by omega⟩
  let ind : ZMod n → Fin m → ℝ := fun i k =>
    if min (L i c) (L (i + 1) c) ≤ e ⟨k.1, by omega⟩ ∧
       e ⟨k.1 + 1, by omega⟩ ≤ max (L i c) (L (i + 1) c) then seg_len k else 0
  have htele_edge : ∀ i : ZMod n, |L (i + 1) c - L i c| = ∑ k : Fin m, ind i k := by
    intro i
    set a := min (L i c) (L (i + 1) c)
    set b := max (L i c) (L (i + 1) c)
    have hab_eq : |L (i + 1) c - L i c| = b - a := by
      dsimp [a, b]
      rcases le_total (L i c) (L (i + 1) c) with hle | hle
      · rw [abs_of_nonneg (by linarith), max_eq_right hle, min_eq_left hle]
      · rw [abs_of_nonpos (by linarith), max_eq_left hle, min_eq_right hle]; ring
    rw [hab_eq]
    have haT : a ∈ T := by
      dsimp [a]; rcases le_total (L i c) (L (i + 1) c) with hle | hle
      · rw [min_eq_left hle]; exact hLT i
      · rw [min_eq_right hle]; exact hLT (i + 1)
    have hbT : b ∈ T := by
      dsimp [b]; rcases le_total (L i c) (L (i + 1) c) with hle | hle
      · rw [max_eq_right hle]; exact hLT (i + 1)
      · rw [max_eq_left hle]; exact hLT i
    obtain ⟨ka, hka⟩ := he_range a haT
    obtain ⟨kb, hkb⟩ := he_range b hbT
    have hka_le_kb : ka.1 ≤ kb.1 := by
      have : e ka ≤ e kb := by rw [hka, hkb]; exact min_le_max
      exact e.le_iff_le.mp this
    have hsum_Ico : ∑ k : Fin m, ind i k =
        ∑ k ∈ Finset.Ico ka.1 kb.1,
          if hk : k < m then e ⟨k + 1, by omega⟩ - e ⟨k, by omega⟩ else 0 := by
      have hfin_eq : ∑ k : Fin m, ind i k =
          ∑ k ∈ Finset.range m, if hk : k < m then ind i ⟨k, hk⟩ else 0 := by
        rw [← Fin.sum_univ_eq_sum_range]
        apply Finset.sum_congr rfl
        intro k _
        simp [k.2]
      rw [hfin_eq]
      have hsub : Finset.Ico ka.1 kb.1 ⊆ Finset.range m := by
        intro k hk
        rw [Finset.mem_Ico] at hk
        rw [Finset.mem_range]
        omega
      rw [← Finset.sum_subset hsub]
      · apply Finset.sum_congr rfl
        intro k hk
        rw [Finset.mem_Ico] at hk
        have hkm : k < m := by omega
        simp only [hkm, ↓reduceDIte, ind, seg_len]
        have h1 : a ≤ e ⟨k, by omega⟩ := by
          rw [← hka]; exact e.monotone (by simp [Fin.le_def]; omega)
        have h2 : e ⟨k + 1, by omega⟩ ≤ b := by
          rw [← hkb]; exact e.monotone (by simp [Fin.le_def]; omega)
        rw [if_pos ⟨h1, h2⟩]
      · intro k hk hnot
        rw [Finset.mem_range] at hk
        rw [Finset.mem_Ico] at hnot
        simp only [hk, ↓reduceDIte, ind]
        rw [if_neg]
        rintro ⟨h1, h2⟩
        have h1' : ka ≤ ⟨k, by omega⟩ := e.le_iff_le.mp (by rw [hka]; exact h1)
        have h2' : ⟨k + 1, by omega⟩ ≤ kb := e.le_iff_le.mp (by rw [hkb]; exact h2)
        simp only [Fin.le_def] at h1' h2'
        omega
    rw [hsum_Ico]
    have hkb_lt : kb.1 < T.card := kb.2
    have htele_nat : ∀ (r : ℕ) (hkr : ka.1 ≤ r) (hrb : r ≤ kb.1),
        ∑ k ∈ Finset.Ico ka.1 r, (if hk : k < m then e ⟨k + 1, by omega⟩ - e ⟨k, by omega⟩ else 0) =
        e ⟨r, by omega⟩ - e ka := by
      intro r hkr hrb
      induction r, hkr using Nat.le_induction with
      | base => simp
      | succ s hs ih =>
        rw [Finset.sum_Ico_succ_top hs, ih (by omega)]
        have hsm : s < m := by omega
        simp only [hsm, ↓reduceDIte]
        ring
    rw [htele_nat kb.1 hka_le_kb le_rfl, hkb, hka]
  calc ∑ i : ZMod n, |L (i + 1) c - L i c|
      = ∑ i : ZMod n, ∑ k : Fin m, ind i k := Finset.sum_congr rfl (fun i _ => htele_edge i)
    _ = ∑ k : Fin m, ∑ i : ZMod n, ind i k := Finset.sum_comm
    _ ≤ ∑ k : Fin m, 2 * seg_len k := by
        apply Finset.sum_le_sum
        intro k _
        set xk : ℝ := (e ⟨k.1, by omega⟩ + e ⟨k.1 + 1, by omega⟩) / 2
        have hlt_e : e ⟨k.1, by omega⟩ < e ⟨k.1 + 1, by omega⟩ := e.strictMono (by simp [Fin.lt_def])
        have hseg_nn : 0 ≤ seg_len k := by dsimp [seg_len]; linarith
        have hcr := hcross xk
        have hsub : Finset.univ.filter (fun i : ZMod n =>
            min (L i c) (L (i + 1) c) ≤ e ⟨k.1, by omega⟩ ∧
            e ⟨k.1 + 1, by omega⟩ ≤ max (L i c) (L (i + 1) c)) ⊆
            Finset.univ.filter (fun i : ZMod n =>
              min (L i c) (L (i + 1) c) < xk ∧ xk < max (L i c) (L (i + 1) c)) := by
          intro i hi
          rw [Finset.mem_filter] at hi ⊢
          refine ⟨Finset.mem_univ _, ?_, ?_⟩ <;> dsimp [xk] <;> linarith [hi.2.1, hi.2.2]
        have hcard_le : (Finset.univ.filter (fun i : ZMod n =>
            min (L i c) (L (i + 1) c) ≤ e ⟨k.1, by omega⟩ ∧
            e ⟨k.1 + 1, by omega⟩ ≤ max (L i c) (L (i + 1) c))).card ≤ 2 :=
          le_trans (Finset.card_le_card hsub) hcr
        have hsum_eq : ∑ i : ZMod n, ind i k =
            ((Finset.univ.filter (fun i : ZMod n =>
              min (L i c) (L (i + 1) c) ≤ e ⟨k.1, by omega⟩ ∧
              e ⟨k.1 + 1, by omega⟩ ≤ max (L i c) (L (i + 1) c))).card : ℝ) * seg_len k := by
          dsimp [ind]
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        rw [hsum_eq]
        have hcard_r : ((Finset.univ.filter (fun i : ZMod n =>
            min (L i c) (L (i + 1) c) ≤ e ⟨k.1, by omega⟩ ∧
            e ⟨k.1 + 1, by omega⟩ ≤ max (L i c) (L (i + 1) c))).card : ℝ) ≤ 2 := by
          exact_mod_cast hcard_le
        exact mul_le_mul_of_nonneg_right hcard_r hseg_nn
    _ = 2 * ∑ k : Fin m, seg_len k := (Finset.mul_sum _ _ _).symm
    _ = 2 := by
        have htele_all : ∑ k : Fin m, seg_len k = 1 := by
          have hfin_eq : ∑ k : Fin m, seg_len k =
              ∑ k ∈ Finset.range m, if hk : k < m then e ⟨k + 1, by omega⟩ - e ⟨k, by omega⟩ else 0 := by
            rw [← Fin.sum_univ_eq_sum_range]
            apply Finset.sum_congr rfl
            intro k _
            simp [k.2, seg_len]
          rw [hfin_eq]
          have hrec : ∀ (r : ℕ) (hr : r ≤ m),
              ∑ k ∈ Finset.range r, (if hk : k < m then e ⟨k + 1, by omega⟩ - e ⟨k, by omega⟩ else 0) =
              e ⟨r, by omega⟩ - e ⟨0, by omega⟩ := by
            intro r hr
            induction r with
            | zero => simp
            | succ s ih =>
              rw [Finset.sum_range_succ, ih (by omega)]
              have hsm : s < m := by omega
              simp only [hsm, ↓reduceDIte]
              ring
          rw [hrec m le_rfl, he0, helast]
          ring
        rw [htele_all, mul_one]

private lemma sum_sq_le_two
    {ι : Type*} [Fintype ι] (a : ι → ℝ)
    (hsum0 : ∑ i : ι, a i = 0)
    (habs_le : ∑ i : ι, |a i| ≤ 2) :
    ∑ i : ι, (a i) ^ 2 ≤ 2 := by
  classical
  let posS : Finset ι := Finset.univ.filter (fun i => 0 ≤ a i)
  let negS : Finset ι := Finset.univ.filter (fun i => ¬ 0 ≤ a i)
  have hdisj : Disjoint posS negS := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hunion : posS ∪ negS = Finset.univ := by
    ext i; simp only [Finset.mem_union, posS, negS, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
  have hsum_pos_eq : ∑ i ∈ posS, |a i| = ∑ i ∈ posS, a i :=
    Finset.sum_congr rfl (fun i hi => abs_of_nonneg (Finset.mem_filter.mp hi).2)
  have hsum_neg_eq : ∑ i ∈ negS, |a i| = -(∑ i ∈ negS, a i) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun i hi => abs_of_neg (lt_of_not_ge (Finset.mem_filter.mp hi).2))
  have hsplit_a : ∑ i ∈ posS, a i + ∑ i ∈ negS, a i = 0 := by
    rw [← Finset.sum_union hdisj, hunion, hsum0]
  have hsplit_abs : ∑ i ∈ posS, |a i| + ∑ i ∈ negS, |a i| ≤ 2 := by
    rw [← Finset.sum_union hdisj, hunion]; exact habs_le
  have hpos_le1 : ∑ i ∈ posS, |a i| ≤ 1 := by linarith
  have hneg_le1 : ∑ i ∈ negS, |a i| ≤ 1 := by linarith
  have hsum_sq_le : ∀ s : Finset ι, ∑ i ∈ s, (a i) ^ 2 ≤ (∑ i ∈ s, |a i|) ^ 2 := by
    intro s
    have h1 : ∑ i ∈ s, (a i) ^ 2 = ∑ i ∈ s, |a i| ^ 2 :=
      Finset.sum_congr rfl (fun i _ => (sq_abs (a i)).symm)
    rw [h1]
    exact Finset.sum_sq_le_sq_sum_of_nonneg (fun i _ => abs_nonneg (a i))
  have hpos_nn : 0 ≤ ∑ i ∈ posS, |a i| := Finset.sum_nonneg (fun i _ => abs_nonneg (a i))
  have hneg_nn : 0 ≤ ∑ i ∈ negS, |a i| := Finset.sum_nonneg (fun i _ => abs_nonneg (a i))
  have hsplit_sq : ∑ i : ι, (a i) ^ 2 = ∑ i ∈ posS, (a i) ^ 2 + ∑ i ∈ negS, (a i) ^ 2 := by
    rw [← Finset.sum_union hdisj, hunion]
  have hp1 : ∑ i ∈ posS, (a i) ^ 2 ≤ 1 := by
    have := hsum_sq_le posS; nlinarith
  have hn1 : ∑ i ∈ negS, (a i) ^ 2 ≤ 1 := by
    have := hsum_sq_le negS; nlinarith
  linarith

/-- Unit 39: PutnamBench.putnam_1966_b1 (Putnam 1966 B1). Prove exactly this statement; do not change it. -/
theorem proof (n : ℕ)
(hn : n ≥ 3)
(L : ZMod n → (EuclideanSpace ℝ (Fin 2)))
(hsq : ∀ i : ZMod n, L i 0 ∈ Set.Icc 0 1 ∧ L i 1 ∈ Set.Icc 0 1)
(hnoncol : ∀ i j k : ZMod n, i ≠ j ∧ j ≠ k ∧ k ≠ i → ¬Collinear ℝ {L i, L j, L k})
(hconvex : ∀ i : ZMod n, segment ℝ (L i) (L (i + 1)) ∩ interior (convexHull ℝ {L j | j : ZMod n}) = ∅)
: ∑ i : Fin n, (dist (L i) (L (i + 1)))^2 ≤ 4 := by
  haveI : NeZero n := ⟨by omega⟩
  have hsq_coord : ∀ c : Fin 2, ∑ i : ZMod n, (L (i + 1) c - L i c) ^ 2 ≤ 2 := by
    intro c
    apply sum_sq_le_two
    · rw [Finset.sum_sub_distrib]
      have hshift : ∑ i : ZMod n, L (i + 1) c = ∑ i : ZMod n, L i c :=
        Fintype.sum_equiv (Equiv.addRight (1 : ZMod n)) _ _ (fun _ => rfl)
      linarith
    · exact variation_le_two n L hsq c (crossing_le_two n hn L hnoncol hconvex c)
  have hsum_fin_zmod : ∑ i : Fin n, (dist (L i) (L (i + 1))) ^ 2 =
      ∑ i : ZMod n, (dist (L i) (L (i + 1))) ^ 2 := by
    let e : Fin n ≃ ZMod n :=
      ⟨fun i => (i : ZMod n), fun x => ⟨x.val, x.val_lt⟩,
       fun i => Fin.ext (by simp [ZMod.val_natCast, Nat.mod_eq_of_lt i.2]),
       fun x => by simp⟩
    exact Fintype.sum_equiv e _ _ (fun _ => rfl)
  rw [hsum_fin_zmod]
  have hdist_sq : ∀ i : ZMod n, (dist (L i) (L (i + 1))) ^ 2 =
      (L (i + 1) 0 - L i 0) ^ 2 + (L (i + 1) 1 - L i 1) ^ 2 := by
    intro i
    rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
    simp [Real.dist_eq]
    ring
  simp_rw [hdist_sq, Finset.sum_add_distrib]
  linarith [hsq_coord 0, hsq_coord 1]

end Thsis.Unit39
