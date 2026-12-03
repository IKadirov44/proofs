import Statements.PutnamBench.Putnam1964B3

open Set Function Filter Topology
open PutnamBench

namespace Thsis.Unit22

/-- Unit 22: PutnamBench.putnam_1964_b3 (Putnam 1964 B3). Prove exactly this statement; do not change it. -/
theorem proof (f : ℝ → ℝ)
(hf : Continuous f ∧ ∀ α > 0, Tendsto (fun n : ℕ ↦ f (n * α)) atTop (𝓝 0))
: (Tendsto f atTop (𝓝 0)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let F : ℕ → Set ℝ := fun N => ⋂ (n : ℕ) (_ : N ≤ n), {α : ℝ | |f (n * α)| ≤ ε / 2}
  let S : ℕ → Set ℝ := fun k =>
    match k with
    | 0 => Set.Iic (0 : ℝ)
    | N + 1 => F N
  have hS_closed : ∀ k, IsClosed (S k) := by
    intro k
    cases k with
    | zero => exact isClosed_Iic
    | succ N =>
      apply isClosed_iInter
      intro n
      apply isClosed_iInter
      intro _
      have hcont : Continuous (fun α : ℝ => |f ((n : ℝ) * α)|) :=
        continuous_abs.comp (hf.1.comp (continuous_const.mul continuous_id))
      exact isClosed_le hcont continuous_const
  have hS_cover : ⋃ k : ℕ, S k = Set.univ := by
    ext α
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    by_cases hα : α ≤ 0
    · exact ⟨0, hα⟩
    · push Not at hα
      have ht := hf.2 α hα
      rw [Metric.tendsto_atTop] at ht
      rcases ht (ε / 2) (by linarith) with ⟨N, hN⟩
      refine ⟨N + 1, ?_⟩
      simp only [S, F, Set.mem_iInter, Set.mem_setOf_eq]
      intro n hn
      have hdist := hN n hn
      rw [Real.dist_eq, sub_zero] at hdist
      exact le_of_lt hdist
  have hdense : Dense (⋃ k : ℕ, interior (S k)) :=
    dense_iUnion_interior_of_closed hS_closed hS_cover
  have hne : (Set.Ioi (0 : ℝ) ∩ ⋃ k : ℕ, interior (S k)).Nonempty :=
    hdense.inter_open_nonempty (Set.Ioi (0 : ℝ)) isOpen_Ioi ⟨1, by norm_num⟩
  rcases hne with ⟨α₀, hα₀_pos, hα₀_mem⟩
  rw [Set.mem_iUnion] at hα₀_mem
  rcases hα₀_mem with ⟨k, hα₀_k⟩
  have hk_ne : k ≠ 0 := by
    rintro rfl
    have : α₀ ∈ S 0 := interior_subset hα₀_k
    have hle : α₀ ≤ 0 := this
    have hgt : 0 < α₀ := hα₀_pos
    linarith
  obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk_ne
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hα₀_k
  rcases hα₀_k with ⟨δ, hδ_pos, hball⟩
  set r : ℝ := min (δ / 2) (α₀ / 2)
  have hr_pos : 0 < r := lt_min (by linarith) (by linarith [show (0 : ℝ) < α₀ from hα₀_pos])
  set a : ℝ := α₀ - r
  set b : ℝ := α₀ + r
  have ha_pos : 0 < a := by
    have : r ≤ α₀ / 2 := min_le_right _ _
    dsimp [a]
    linarith [show (0 : ℝ) < α₀ from hα₀_pos]
  have hab : a < b := by dsimp [a, b]; linarith
  have hIcc_sub : Set.Icc a b ⊆ F N := by
    intro α hα
    apply hball
    rw [Metric.mem_ball, Real.dist_eq]
    have h1 : r ≤ δ / 2 := min_le_left _ _
    rw [abs_lt]
    constructor <;> linarith [hα.1, hα.2]
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (a / (b - a))
  set M : ℕ := max (max N 1) M₀
  have hMN : N ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have hM1 : 1 ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  have hMM₀ : M₀ ≤ M := le_max_right _ _
  refine ⟨(M : ℝ) * a, fun x hx => ?_⟩
  set n : ℕ := Nat.floor (x / a)
  have hxa_ge : (M : ℝ) ≤ x / a := by
    rw [le_div_iff₀ ha_pos]
    exact hx
  have hn_ge_M : M ≤ n := Nat.le_floor hxa_ge
  have hn_ge_N : N ≤ n := le_trans hMN hn_ge_M
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hna_le_x : (n : ℝ) * a ≤ x := by
    have h1 : (n : ℝ) ≤ x / a := Nat.floor_le (le_trans (Nat.cast_nonneg M) hxa_ge)
    rwa [le_div_iff₀ ha_pos] at h1
  have hx_lt_n1a : x < ((n : ℝ) + 1) * a := by
    have h1 : x / a < (n : ℝ) + 1 := Nat.lt_floor_add_one (x / a)
    rwa [div_lt_iff₀ ha_pos] at h1
  have hn1a_le_nb : ((n : ℝ) + 1) * a ≤ (n : ℝ) * b := by
    have hba_pos : 0 < b - a := sub_pos.mpr hab
    have hn_gt : a / (b - a) < (n : ℝ) :=
      lt_of_lt_of_le hM₀ (by exact_mod_cast (le_trans hMM₀ hn_ge_M))
    rw [div_lt_iff₀ hba_pos] at hn_gt
    nlinarith
  have hx_le_nb : x ≤ (n : ℝ) * b := le_trans (le_of_lt hx_lt_n1a) hn1a_le_nb
  set α : ℝ := x / (n : ℝ)
  have hα_mem : α ∈ Set.Icc a b := by
    constructor
    · dsimp [α]
      rw [le_div_iff₀ hn_pos]
      linarith
    · dsimp [α]
      rw [div_le_iff₀ hn_pos]
      linarith
  have hα_FN : α ∈ F N := hIcc_sub hα_mem
  simp only [F, Set.mem_iInter, Set.mem_setOf_eq] at hα_FN
  have hfx_le : |f ((n : ℝ) * α)| ≤ ε / 2 := hα_FN n hn_ge_N
  have hmul : (n : ℝ) * α = x := mul_div_cancel₀ x (ne_of_gt hn_pos)
  rw [hmul] at hfx_le
  rw [Real.dist_eq, sub_zero]
  linarith

end Thsis.Unit22

