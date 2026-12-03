import Statements.PutnamBench.Putnam1964A6

open Set Function Filter Topology
open PutnamBench

namespace Thsis.Unit19

/-- Unit 19: PutnamBench.putnam_1964_a6 (Putnam 1964 A6). Prove exactly this statement; do not change it. -/
theorem proof (S : Finset ℝ)
(pairs : Set (ℝ × ℝ))
(hpairs : pairs = {(a, b) | (a ∈ S) ∧ (b ∈ S) ∧ (a < b)})
(distance : ℝ × ℝ → ℝ)
(hdistance : distance = fun (a, b) ↦ b - a)
(hrepdist : ∀ p ∈ pairs, (∃ m ∈ pairs, distance m > distance p) → ∃ q ∈ pairs, q ≠ p ∧ distance p = distance q)
: (∀ p q : pairs, q ≠ p → ∃ r : ℚ, distance p / distance q = r) := by
  rintro ⟨⟨a_p, b_p⟩, hp_mem⟩ ⟨⟨a_q, b_q⟩, hq_mem⟩ _
  rw [hpairs] at hp_mem hq_mem
  rcases hp_mem with ⟨hap, hbp, habp⟩
  rcases hq_mem with ⟨haq, hbq, habq⟩
  have hSne : S.Nonempty := ⟨a_p, hap⟩
  set x₀ : ℝ := S.min' hSne
  set x₁ : ℝ := S.max' hSne
  have hx₀_mem : x₀ ∈ S := Finset.min'_mem S hSne
  have hx₁_mem : x₁ ∈ S := Finset.max'_mem S hSne
  have hx₀_le : ∀ z ∈ S, x₀ ≤ z := fun z hz => Finset.min'_le S z hz
  have hle_x₁ : ∀ z ∈ S, z ≤ x₁ := fun z hz => Finset.le_max' S z hz
  have hx₀_lt_x₁ : x₀ < x₁ := lt_of_le_of_lt (hx₀_le a_p hap) (lt_of_lt_of_le habp (hle_x₁ b_p hbp))
  set M : ℝ := x₁ - x₀
  have hM_pos : 0 < M := sub_pos.mpr hx₀_lt_x₁
  have hmax_pair : (x₀, x₁) ∈ pairs := by
    rw [hpairs]
    exact ⟨hx₀_mem, hx₁_mem, hx₀_lt_x₁⟩
  have hcontra : ∀ (ψ : ℝ →ₗ[ℚ] ℚ), ψ M = 0 →
      ∀ (u v : ℝ), u ∈ S → v ∈ S → u < v →
      (∀ z ∈ S, ψ u ≤ ψ z) →
      (∀ z ∈ S, ψ z ≤ ψ v) →
      (∀ z ∈ S, ψ z = ψ u → u ≤ z) →
      (∀ z ∈ S, ψ z = ψ v → z ≤ v) →
      ψ u < ψ v → False := by
    intro ψ hψM u v hu hv huv hmin hmax hmin_first hmax_last hlt
    have huv_pair : (u, v) ∈ pairs := by
      rw [hpairs]
      exact ⟨hu, hv, huv⟩
    have hlt_max : distance (x₀, x₁) > distance (u, v) := by
      rw [hdistance]
      dsimp only
      have hle : v - u ≤ x₁ - x₀ := by linarith [hx₀_le u hu, hle_x₁ v hv]
      have hne : v - u ≠ x₁ - x₀ := by
        intro heq
        have hψeq : ψ (v - u) = ψ M := by dsimp [M]; rw [heq]
        rw [map_sub, hψM] at hψeq
        linarith
      exact lt_of_le_of_ne hle hne
    obtain ⟨⟨u', v'⟩, hw_pair, hw_ne, hw_dist⟩ := hrepdist (u, v) huv_pair ⟨(x₀, x₁), hmax_pair, hlt_max⟩
    rw [hpairs] at hw_pair
    rcases hw_pair with ⟨hu', hv', _⟩
    rw [hdistance] at hw_dist
    dsimp only at hw_dist
    have hψ_eq : ψ (v' - u') = ψ (v - u) := by rw [← hw_dist]
    rw [map_sub, map_sub] at hψ_eq
    have hu'_ge : ψ u ≤ ψ u' := hmin u' hu'
    have hv'_le : ψ v' ≤ ψ v := hmax v' hv'
    have hψu' : ψ u' = ψ u := by linarith
    have hψv' : ψ v' = ψ v := by linarith
    have hu_le : u ≤ u' := hmin_first u' hu' hψu'
    have hv'_le_v : v' ≤ v := hmax_last v' hv' hψv'
    have hu_eq : u' = u := by linarith
    have hv_eq : v' = v := by linarith
    exact hw_ne (Prod.ext hu_eq hv_eq)
  have hrat : ∀ z ∈ S, ∃ r : ℚ, z - x₀ = (r : ℝ) * M := by
    intro z hz
    set P : Submodule ℚ ℝ := Submodule.span ℚ ({M} : Set ℝ)
    by_cases hmem : z - x₀ ∈ P
    · rw [Submodule.mem_span_singleton] at hmem
      rcases hmem with ⟨r, hr⟩
      exact ⟨r, by simpa [Rat.smul_def] using hr.symm⟩
    · exfalso
      obtain ⟨φ, hφz, hφP⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hmem inferInstance
      have hφM : φ M = 0 := by
        have hM_mem : M ∈ P := Submodule.subset_span (Set.mem_singleton M)
        have : φ M ∈ P.map φ := Submodule.mem_map_of_mem hM_mem
        rw [hφP] at this
        exact this
      have hφ_ne : φ z ≠ φ x₀ := by
        intro heq
        apply hφz
        rw [map_sub, heq, sub_self]
      have hImg_ne : (S.image φ).Nonempty := hSne.image φ
      set m : ℚ := (S.image φ).min' hImg_ne
      set Mφ : ℚ := (S.image φ).max' hImg_ne
      have hm_le : ∀ y ∈ S, m ≤ φ y := fun y hy => Finset.min'_le _ _ (Finset.mem_image_of_mem φ hy)
      have hle_Mφ : ∀ y ∈ S, φ y ≤ Mφ := fun y hy => Finset.le_max' _ _ (Finset.mem_image_of_mem φ hy)
      have hm_lt_Mφ : m < Mφ := by
        have hle : m ≤ Mφ := le_trans (hm_le z hz) (hle_Mφ z hz)
        refine lt_of_le_of_ne hle ?_
        intro heq
        have hz_eq : φ z = m := le_antisymm (heq ▸ hle_Mφ z hz) (hm_le z hz)
        have hx0_eq : φ x₀ = m := le_antisymm (heq ▸ hle_Mφ x₀ hx₀_mem) (hm_le x₀ hx₀_mem)
        exact hφ_ne (hz_eq.trans hx0_eq.symm)
      set S_min : Finset ℝ := S.filter (fun y => φ y = m)
      set S_max : Finset ℝ := S.filter (fun y => φ y = Mφ)
      have hSmin_ne : S_min.Nonempty := by
        have hm_mem : m ∈ S.image φ := Finset.min'_mem _ hImg_ne
        rcases Finset.mem_image.mp hm_mem with ⟨y, hy, hφy⟩
        exact ⟨y, Finset.mem_filter.mpr ⟨hy, hφy⟩⟩
      have hSmax_ne : S_max.Nonempty := by
        have hM_mem : Mφ ∈ S.image φ := Finset.max'_mem _ hImg_ne
        rcases Finset.mem_image.mp hM_mem with ⟨y, hy, hφy⟩
        exact ⟨y, Finset.mem_filter.mpr ⟨hy, hφy⟩⟩
      set a₀ : ℝ := S_min.min' hSmin_ne
      set b₀ : ℝ := S_max.max' hSmax_ne
      set a₁ : ℝ := S_max.min' hSmax_ne
      set b₁ : ℝ := S_min.max' hSmin_ne
      have ha₀ : a₀ ∈ S ∧ φ a₀ = m := Finset.mem_filter.mp (Finset.min'_mem S_min hSmin_ne)
      have hb₀ : b₀ ∈ S ∧ φ b₀ = Mφ := Finset.mem_filter.mp (Finset.max'_mem S_max hSmax_ne)
      have ha₁ : a₁ ∈ S ∧ φ a₁ = Mφ := Finset.mem_filter.mp (Finset.min'_mem S_max hSmax_ne)
      have hb₁ : b₁ ∈ S ∧ φ b₁ = m := Finset.mem_filter.mp (Finset.max'_mem S_min hSmin_ne)
      have ha₀_ne_b₀ : a₀ ≠ b₀ := by
        intro heq
        have : m = Mφ := ha₀.2.symm.trans (heq ▸ hb₀.2)
        linarith
      rcases lt_or_gt_of_ne ha₀_ne_b₀ with hlt | hgt
      · exact hcontra φ hφM a₀ b₀ ha₀.1 hb₀.1 hlt
          (fun y hy => ha₀.2 ▸ hm_le y hy)
          (fun y hy => hb₀.2 ▸ hle_Mφ y hy)
          (fun y hy hφy => Finset.min'_le S_min y (Finset.mem_filter.mpr ⟨hy, hφy.trans ha₀.2⟩))
          (fun y hy hφy => Finset.le_max' S_max y (Finset.mem_filter.mpr ⟨hy, hφy.trans hb₀.2⟩))
          (by rw [ha₀.2, hb₀.2]; exact hm_lt_Mφ)
      · have ha₁_le_b₀ : a₁ ≤ b₀ := Finset.min'_le S_max b₀ (Finset.max'_mem S_max hSmax_ne)
        have ha₀_le_b₁ : a₀ ≤ b₁ := Finset.le_max' S_min a₀ (Finset.min'_mem S_min hSmin_ne)
        have ha₁_lt_b₁ : a₁ < b₁ := lt_of_le_of_lt ha₁_le_b₀ (lt_of_lt_of_le hgt ha₀_le_b₁)
        exact hcontra (-φ) (by simp [hφM]) a₁ b₁ ha₁.1 hb₁.1 ha₁_lt_b₁
          (fun y hy => by simp only [LinearMap.neg_apply, neg_le_neg_iff, ha₁.2]; exact hle_Mφ y hy)
          (fun y hy => by simp only [LinearMap.neg_apply, neg_le_neg_iff, hb₁.2]; exact hm_le y hy)
          (fun y hy hφy => by
            simp only [LinearMap.neg_apply, neg_inj, ha₁.2] at hφy
            exact Finset.min'_le S_max y (Finset.mem_filter.mpr ⟨hy, hφy⟩))
          (fun y hy hφy => by
            simp only [LinearMap.neg_apply, neg_inj, hb₁.2] at hφy
            exact Finset.le_max' S_min y (Finset.mem_filter.mpr ⟨hy, hφy⟩))
          (by simp only [LinearMap.neg_apply, neg_lt_neg_iff, ha₁.2, hb₁.2]; exact hm_lt_Mφ)
  rcases hrat a_p hap with ⟨rap, hrap⟩
  rcases hrat b_p hbp with ⟨rbp, hrbp⟩
  rcases hrat a_q haq with ⟨raq, hraq⟩
  rcases hrat b_q hbq with ⟨rbq, hrbq⟩
  refine ⟨(rbp - rap) / (rbq - raq), ?_⟩
  rw [hdistance]
  dsimp only
  have hdp : b_p - a_p = ((rbp - rap : ℚ) : ℝ) * M := by
    push_cast
    linarith
  have hdq : b_q - a_q = ((rbq - raq : ℚ) : ℝ) * M := by
    push_cast
    linarith
  have hM_ne : M ≠ 0 := ne_of_gt hM_pos
  have hdq_ne : ((rbq - raq : ℚ) : ℝ) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hdq
    linarith
  rw [hdp, hdq, mul_div_mul_right _ _ hM_ne]
  push_cast
  rfl

end Thsis.Unit19

