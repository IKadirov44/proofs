import Statements.PutnamBench.Putnam1963B6

open Topology Filter Polynomial
open PutnamBench

namespace Thsis.Unit14

/-- Unit 14: PutnamBench.putnam_1963_b6 (Putnam 1963 B6). Prove exactly this statement; do not change it. -/
theorem proof (d : ℕ)
(S : Set (Fin d → ℝ) → Set (Fin d → ℝ))
(hS : S = fun A : Set (Fin d → ℝ) => ⋃ p ∈ A, ⋃ q ∈ A, segment ℝ p q)
(A : ℕ → Set (Fin d → ℝ))
(ddim : 1 ≤ d ∧ d ≤ 3)
(hA0 : Nonempty (A 0))
(hAn : ∀ n ≥ 1, A n = S (A (n - 1)))
: ∀ n ≥ 2, A n = A (n + 1) := by
  have hS_mono : ∀ B : Set (Fin d → ℝ), B ⊆ S B := by
    intro B x hx
    rw [hS]
    exact Set.mem_biUnion hx (Set.mem_biUnion hx (left_mem_segment ℝ x x))
  have hS_sub_hull : ∀ B : Set (Fin d → ℝ), B ⊆ convexHull ℝ (A 0) → S B ⊆ convexHull ℝ (A 0) := by
    intro B hB x hx
    rw [hS] at hx
    simp only [Set.mem_iUnion, exists_prop] at hx
    rcases hx with ⟨p, hp, q, hq, hxpq⟩
    exact (convex_convexHull ℝ (A 0)).segment_subset (hB hp) (hB hq) hxpq
  have hA_mono : ∀ n, A n ⊆ A (n + 1) := by
    intro n
    rw [hAn (n + 1) (by omega)]
    exact hS_mono (A n)
  have hA_mono_le : ∀ {m n}, m ≤ n → A m ⊆ A n := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base => exact Set.Subset.rfl
    | succ k _ ih => exact Set.Subset.trans ih (hA_mono k)
  have hA_sub_hull : ∀ n, A n ⊆ convexHull ℝ (A 0) := by
    intro n
    induction n with
    | zero => exact subset_convexHull ℝ (A 0)
    | succ k ih =>
      rw [hAn (k + 1) (by omega)]
      exact hS_sub_hull (A k) ih
  have hA1 : A 1 = S (A 0) := hAn 1 (by omega)
  have hA2 : A 2 = S (A 1) := hAn 2 (by omega)
  have hseg_A1 : ∀ {p q}, p ∈ A 0 → q ∈ A 0 → segment ℝ p q ⊆ A 1 := by
    intro p q hp hq x hx
    rw [hA1, hS]
    exact Set.mem_biUnion hp (Set.mem_biUnion hq hx)
  have hseg_A2 : ∀ {p q}, p ∈ A 1 → q ∈ A 1 → segment ℝ p q ⊆ A 2 := by
    intro p q hp hq x hx
    rw [hA2, hS]
    exact Set.mem_biUnion hp (Set.mem_biUnion hq hx)
  have hcomb_seg : ∀ {p q : Fin d → ℝ} {u v : ℝ}, 0 ≤ u → 0 ≤ v → u + v = 1 →
      u • p + v • q ∈ segment ℝ p q :=
    fun {p q u v} hu hv huv => ⟨u, v, hu, hv, huv, rfl⟩
  have hhull_sub_A2 : convexHull ℝ (A 0) ⊆ A 2 := by
    intro x hx
    obtain ⟨ι, hfin, z, w, hz, hind, hw_pos, hw_sum, hwx⟩ :=
      eq_pos_convex_span_of_mem_convexHull hx
    have hcard_le : Fintype.card ι ≤ 4 := by
      have h1 := hind.card_le_finrank_succ
      have h2 : Module.finrank ℝ ↥(vectorSpan ℝ (Set.range z)) ≤ Module.finrank ℝ (Fin d → ℝ) :=
        Submodule.finrank_le _
      rw [Module.finrank_fin_fun] at h2
      omega
    let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
    have hz' : ∀ i, (z ∘ e) i ∈ A 0 := fun i => hz ⟨e i, rfl⟩
    have hw'_pos : ∀ i, 0 < (w ∘ e) i := fun i => hw_pos (e i)
    have hw'_sum : ∑ i, (w ∘ e) i = 1 := by
      simpa using (Fintype.sum_equiv e (w ∘ e) w (fun _ => rfl)).trans hw_sum
    have hwx' : ∑ i, (w ∘ e) i • (z ∘ e) i = x := by
      have := Fintype.sum_equiv e (fun i => (w ∘ e) i • (z ∘ e) i) (fun j => w j • z j) (fun _ => rfl)
      exact this.trans hwx
    have haux : ∀ (k : ℕ) (z' : Fin k → Fin d → ℝ) (w' : Fin k → ℝ),
        k ≤ 4 → (∀ i, z' i ∈ A 0) → (∀ i, 0 < w' i) →
        ∑ i, w' i = 1 → ∑ i, w' i • z' i = x → x ∈ A 2 := by
      intro k z' w' hcard_le hz' hw'_pos hw'_sum hwx'
      match k with
      | 0 =>
        simp at hw'_sum
      | 1 =>
        rw [Fin.sum_univ_one] at hw'_sum hwx'
        rw [hw'_sum, one_smul] at hwx'
        rw [← hwx']
        exact hA_mono_le (by omega : 0 ≤ 2) (hz' 0)
      | 2 =>
        rw [Fin.sum_univ_two] at hw'_sum hwx'
        rw [← hwx']
        have h1 : w' 0 • z' 0 + w' 1 • z' 1 ∈ A 1 :=
          hseg_A1 (hz' 0) (hz' 1) (hcomb_seg (le_of_lt (hw'_pos 0)) (le_of_lt (hw'_pos 1)) hw'_sum)
        exact hA_mono 1 h1
      | 3 =>
        rw [Fin.sum_univ_three] at hw'_sum hwx'
        set s : ℝ := w' 0 + w' 1
        have hs_pos : 0 < s := add_pos (hw'_pos 0) (hw'_pos 1)
        let q : Fin d → ℝ := (w' 0 / s) • z' 0 + (w' 1 / s) • z' 1
        have hq_mem : q ∈ A 1 := by
          apply hseg_A1 (hz' 0) (hz' 1)
          apply hcomb_seg (div_nonneg (le_of_lt (hw'_pos 0)) (le_of_lt hs_pos))
            (div_nonneg (le_of_lt (hw'_pos 1)) (le_of_lt hs_pos))
          rw [← add_div]
          exact div_self (ne_of_gt hs_pos)
        have hz2_mem : z' 2 ∈ A 1 := hA_mono 0 (hz' 2)
        have hxq : x = s • q + w' 2 • z' 2 := by
          rw [← hwx']
          dsimp [q]
          rw [smul_add, smul_smul, smul_smul]
          have h0 : s * (w' 0 / s) = w' 0 := mul_div_cancel₀ _ (ne_of_gt hs_pos)
          have h1 : s * (w' 1 / s) = w' 1 := mul_div_cancel₀ _ (ne_of_gt hs_pos)
          rw [h0, h1]
        rw [hxq]
        exact hseg_A2 hq_mem hz2_mem (hcomb_seg (le_of_lt hs_pos) (le_of_lt (hw'_pos 2)) hw'_sum)
      | 4 =>
        rw [Fin.sum_univ_four] at hw'_sum hwx'
        set s₁ : ℝ := w' 0 + w' 1
        set s₂ : ℝ := w' 2 + w' 3
        have hs₁_pos : 0 < s₁ := add_pos (hw'_pos 0) (hw'_pos 1)
        have hs₂_pos : 0 < s₂ := add_pos (hw'_pos 2) (hw'_pos 3)
        let q₁ : Fin d → ℝ := (w' 0 / s₁) • z' 0 + (w' 1 / s₁) • z' 1
        let q₂ : Fin d → ℝ := (w' 2 / s₂) • z' 2 + (w' 3 / s₂) • z' 3
        have hq₁_mem : q₁ ∈ A 1 := by
          apply hseg_A1 (hz' 0) (hz' 1)
          apply hcomb_seg (div_nonneg (le_of_lt (hw'_pos 0)) (le_of_lt hs₁_pos))
            (div_nonneg (le_of_lt (hw'_pos 1)) (le_of_lt hs₁_pos))
          rw [← add_div]
          exact div_self (ne_of_gt hs₁_pos)
        have hq₂_mem : q₂ ∈ A 1 := by
          apply hseg_A1 (hz' 2) (hz' 3)
          apply hcomb_seg (div_nonneg (le_of_lt (hw'_pos 2)) (le_of_lt hs₂_pos))
            (div_nonneg (le_of_lt (hw'_pos 3)) (le_of_lt hs₂_pos))
          rw [← add_div]
          exact div_self (ne_of_gt hs₂_pos)
        have hxq : x = s₁ • q₁ + s₂ • q₂ := by
          rw [← hwx']
          dsimp [q₁, q₂]
          rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
          have h0 : s₁ * (w' 0 / s₁) = w' 0 := mul_div_cancel₀ _ (ne_of_gt hs₁_pos)
          have h1 : s₁ * (w' 1 / s₁) = w' 1 := mul_div_cancel₀ _ (ne_of_gt hs₁_pos)
          have h2 : s₂ * (w' 2 / s₂) = w' 2 := mul_div_cancel₀ _ (ne_of_gt hs₂_pos)
          have h3 : s₂ * (w' 3 / s₂) = w' 3 := mul_div_cancel₀ _ (ne_of_gt hs₂_pos)
          rw [h0, h1, h2, h3, add_assoc]
        have hs_sum : s₁ + s₂ = 1 := by dsimp [s₁, s₂]; linarith
        rw [hxq]
        exact hseg_A2 hq₁_mem hq₂_mem (hcomb_seg (le_of_lt hs₁_pos) (le_of_lt hs₂_pos) hs_sum)
      | k + 5 => omega
    exact haux (Fintype.card ι) (z ∘ e) (w ∘ e) hcard_le hz' hw'_pos hw'_sum hwx'
  have hA_eq_hull : ∀ n ≥ 2, A n = convexHull ℝ (A 0) := by
    intro n hn
    exact Set.Subset.antisymm (hA_sub_hull n) (Set.Subset.trans hhull_sub_A2 (hA_mono_le hn))
  intro n hn
  rw [hA_eq_hull n hn, hA_eq_hull (n + 1) (by omega)]

end Thsis.Unit14

