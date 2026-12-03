import Statements.PutnamBench.Putnam1962B3

open MeasureTheory Filter Topology
open PutnamBench

namespace Thsis.Unit7

/-- Unit 7: PutnamBench.putnam_1962_b3 (Putnam 1962 B3). Prove exactly this statement; do not change it. -/
theorem proof (S : Set (EuclideanSpace ℝ (Fin 2)))
(hS : Convex ℝ S ∧ 0 ∈ S)
(htopo : (0 ∈ interior S) ∨ IsClosed S)
(hray : ∀ P : EuclideanSpace ℝ (Fin 2), P ≠ 0 → ∃ Q : EuclideanSpace ℝ (Fin 2), SameRay ℝ P Q ∧ Q ∉ S)
: Bornology.IsBounded S := by
  by_contra hunb
  -- Extract a sequence x n ∈ S with ‖x n‖ > n + 1
  have hex : ∀ n : ℕ, ∃ x ∈ S, (n : ℝ) + 1 < ‖x‖ := by
    intro n
    by_contra h
    push Not at h
    apply hunb
    rw [Metric.isBounded_iff_subset_closedBall 0]
    exact ⟨(n : ℝ) + 1, fun x hx => by simpa [Metric.mem_closedBall, dist_zero_right] using h x hx⟩
  choose x hxS hxnorm using hex
  have hx_pos : ∀ n, 0 < ‖x n‖ := fun n => by
    have : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    linarith [hxnorm n]
  let u : ℕ → EuclideanSpace ℝ (Fin 2) := fun n => ‖x n‖⁻¹ • x n
  have hu_sphere : ∀ n, u n ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    intro n
    simp only [Metric.mem_sphere, dist_zero_right, u, norm_smul, Real.norm_eq_abs,
      abs_inv, abs_of_pos (hx_pos n), inv_mul_cancel₀ (hx_pos n).ne']
  have hcomp : IsCompact (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    isCompact_sphere 0 1
  obtain ⟨v, hv_sphere, φ, hφ_mono, hφ_lim⟩ := hcomp.tendsto_subseq hu_sphere
  have hv_norm : ‖v‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hv_sphere
  have hv_ne : v ≠ 0 := by
    intro h
    rw [h, norm_zero] at hv_norm
    norm_num at hv_norm
  obtain ⟨Q, hsame, hQ_not⟩ := hray v hv_ne
  have hQ_ne : Q ≠ 0 := fun h => hQ_not (h ▸ hS.2)
  rcases hsame with rfl | rfl | ⟨r₁, r₂, hr₁, hr₂, hr_eq⟩
  · exact hv_ne rfl
  · exact hQ_ne rfl
  · let t : ℝ := r₁ / r₂
    have ht_pos : 0 < t := div_pos hr₁ hr₂
    have hQ_eq : Q = t • v := by
      have h1 := congrArg (fun w => r₂⁻¹ • w) hr_eq
      simp only [smul_smul, inv_mul_cancel₀ hr₂.ne', one_smul] at h1
      rw [← h1]
      congr 1
      dsimp [t]
      ring
    -- Helper: for any c ≥ 0 and k with c ≤ ‖x (φ k)‖, c • u (φ k) ∈ S
    have hscaled_mem : ∀ c : ℝ, 0 ≤ c → ∀ k : ℕ, c ≤ ‖x (φ k)‖ → c • u (φ k) ∈ S := by
      intro c hc k hcle
      have hnorm_pos : 0 < ‖x (φ k)‖ := hx_pos (φ k)
      have ha : 0 ≤ 1 - c / ‖x (φ k)‖ := by
        rw [sub_nonneg, div_le_one hnorm_pos]
        exact hcle
      have hb : 0 ≤ c / ‖x (φ k)‖ := div_nonneg hc hnorm_pos.le
      have hmem := hS.1 hS.2 (hxS (φ k)) ha hb (by ring)
      have heq : (1 - c / ‖x (φ k)‖) • (0 : EuclideanSpace ℝ (Fin 2)) +
          (c / ‖x (φ k)‖) • x (φ k) = c • u (φ k) := by
        simp only [smul_zero, zero_add, u, smul_smul, div_eq_mul_inv]
      rwa [← heq]
    have hφ_ge : ∀ k : ℕ, k ≤ φ k := hφ_mono.id_le
    rcases htopo with h0_int | hclosed
    · -- Case 1: 0 ∈ interior S
      rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at h0_int
      obtain ⟨ε, hε, hball⟩ := h0_int
      -- z k = 2 * Q - (2 * t) • u (φ k) → 0
      have hlim_y : Tendsto (fun k => (2 * t) • u (φ k)) atTop (𝓝 ((2 * t) • v)) :=
        hφ_lim.const_smul (2 * t)
      have hlim_z : Tendsto (fun k => (2 : ℝ) • Q - (2 * t) • u (φ k)) atTop (𝓝 0) := by
        have hsub : (2 : ℝ) • Q - (2 * t) • v = 0 := by
          rw [hQ_eq, smul_smul, sub_self]
        rw [← hsub]
        exact tendsto_const_nhds.sub hlim_y
      have hev_z : ∀ᶠ k in atTop, (2 : ℝ) • Q - (2 * t) • u (φ k) ∈ Metric.ball 0 ε :=
        hlim_z.eventually (Metric.ball_mem_nhds 0 hε)
      obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hev_z
      obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 * t)
      let k := max N₁ N₂
      have hy_mem : (2 * t) • u (φ k) ∈ S := by
        apply hscaled_mem (2 * t) (by linarith) k
        have hk1 : (N₂ : ℝ) ≤ (φ k : ℝ) := by
          exact_mod_cast le_trans (le_max_right N₁ N₂) (hφ_ge k)
        linarith [hxnorm (φ k)]
      have hz_mem : (2 : ℝ) • Q - (2 * t) • u (φ k) ∈ S :=
        hball (hN₁ k (le_max_left N₁ N₂))
      have hQ_mem : Q ∈ S := by
        have hmid := hS.1 hy_mem hz_mem (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
        have heq : (1 / 2 : ℝ) • ((2 * t) • u (φ k)) +
            (1 / 2 : ℝ) • ((2 : ℝ) • Q - (2 * t) • u (φ k)) = Q := by
          module
        rwa [← heq]
      exact hQ_not hQ_mem
    · -- Case 2: IsClosed S
      have hlim_t : Tendsto (fun k => t • u (φ k)) atTop (𝓝 Q) := by
        rw [hQ_eq]
        exact hφ_lim.const_smul t
      obtain ⟨N, hN⟩ := exists_nat_gt t
      have hev_mem : ∀ᶠ k in atTop, t • u (φ k) ∈ S := by
        rw [eventually_atTop]
        refine ⟨N, fun k hk => hscaled_mem t ht_pos.le k ?_⟩
        have hk1 : (N : ℝ) ≤ (φ k : ℝ) := by
          exact_mod_cast le_trans hk (hφ_ge k)
        linarith [hxnorm (φ k)]
      exact hQ_not (hclosed.mem_of_tendsto hlim_t hev_mem)

end Thsis.Unit7
