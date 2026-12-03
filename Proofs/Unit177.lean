import Statements.PutnamBench.Putnam1994A5

open Filter Topology
open PutnamBench

namespace Thsis.Unit177

private def sumSet (r : ℕ → ℝ) (k : ℕ) : Set ℝ :=
  {x | ∃ i : Fin k → ℕ, (∀ j l : Fin k, j < l → i j < i l) ∧ x = ∑ j : Fin k, r (i j)}

private lemma nowhere_dense_sumSet (r : ℕ → ℝ) (rpos : ∀ n, r n > 0)
    (rlim : Tendsto r atTop (𝓝 0)) (k : ℕ) :
    ∀ a b : ℝ, a < b → ∃ c d : ℝ, a ≤ c ∧ c < d ∧ d ≤ b ∧ (Set.Ioo c d) ∩ sumSet r k = ∅ := by
  induction k with
  | zero =>
    intro a b hab
    by_cases ha : 0 ≤ a
    · refine ⟨a, b, le_rfl, hab, le_rfl, ?_⟩
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Ioo, sumSet, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨h1, _⟩, _, _, rfl⟩
      simp at h1
      linarith
    · by_cases hb : b ≤ 0
      · refine ⟨a, b, le_rfl, hab, le_rfl, ?_⟩
        ext x
        simp only [Set.mem_inter_iff, Set.mem_Ioo, sumSet, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨⟨_, h2⟩, _, _, rfl⟩
        simp at h2
        linarith
      · refine ⟨0, b, by linarith, by linarith, le_rfl, ?_⟩
        ext x
        simp only [Set.mem_inter_iff, Set.mem_Ioo, sumSet, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨⟨h1, _⟩, _, _, rfl⟩
        simp at h1
  | succ k ih =>
    intro a b hab
    obtain ⟨c₀, d₀, hac₀, hc₀d₀, hd₀b, h_disj₀⟩ := ih a b hab
    let ε : ℝ := (d₀ - c₀) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    have h_ev := Metric.tendsto_atTop.mp rlim ε hε
    obtain ⟨N, hN⟩ := h_ev
    have hN_lt : ∀ n ≥ N, r n < ε := by
      intro n hn
      have := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_pos (rpos n)] at this
      exact this
    let c₁ : ℝ := (c₀ + d₀) / 2
    have hc₀c₁ : c₀ < c₁ := by dsimp [c₁]; linarith
    have hc₁d₀ : c₁ < d₀ := by dsimp [c₁]; linarith
    have h_avoid_fin : ∀ m : ℕ, ∀ c d : ℝ, c < d →
        ∃ c' d' : ℝ, c ≤ c' ∧ c' < d' ∧ d' ≤ d ∧
          ∀ n < m, ∀ y ∈ sumSet r k, r n + y ∉ Set.Ioo c' d' := by
      intro m
      induction m with
      | zero =>
        intro c d hcd
        exact ⟨c, d, le_rfl, hcd, le_rfl, fun n hn => absurd hn (Nat.not_lt_zero n)⟩
      | succ m ihm =>
        intro c d hcd
        obtain ⟨c', d', hcc', hc'd', hd'd, h_prev⟩ := ihm c d hcd
        obtain ⟨u, v, hcu, huv, hvd, h_uv_disj⟩ := ih (c' - r m) (d' - r m) (by linarith)
        refine ⟨u + r m, v + r m, by linarith, by linarith, by linarith, ?_⟩
        intro n hn y hy hmem
        rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hn_lt | rfl
        · exact h_prev n hn_lt y hy ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
        · have hy_mem : y ∈ Set.Ioo u v := ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
          have : y ∈ Set.Ioo u v ∩ sumSet r k := ⟨hy_mem, hy⟩
          rw [h_uv_disj] at this
          exact this
    obtain ⟨c', d', hc₁c', hc'd', hd'd₀, h_avoid_lt⟩ := h_avoid_fin N c₁ d₀ hc₁d₀
    refine ⟨c', d', by linarith, hc'd', by linarith, ?_⟩
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hx_mem, ⟨i, hi_mono, rfl⟩⟩
    let y : ℝ := ∑ j : Fin k, r (i j.succ)
    have hy : y ∈ sumSet r k :=
      ⟨fun j => i j.succ, fun j l hjl => hi_mono j.succ l.succ (Fin.succ_lt_succ_iff.mpr hjl), rfl⟩
    have hx_eq : ∑ j : Fin (k + 1), r (i j) = r (i 0) + y := by
      rw [Fin.sum_univ_succ]
    rw [hx_eq] at hx_mem
    by_cases hi0 : i 0 < N
    · exact h_avoid_lt (i 0) hi0 y hy hx_mem
    · have hi0_ge : N ≤ i 0 := Nat.le_of_not_lt hi0
      have hr_lt : r (i 0) < ε := hN_lt (i 0) hi0_ge
      have hy_mem : y ∈ Set.Ioo c₀ d₀ := by
        refine ⟨?_, ?_⟩
        · have : c₁ - ε = c₀ := by dsimp [c₁, ε]; ring
          linarith [hx_mem.1]
        · have : 0 < r (i 0) := rpos (i 0)
          linarith [hx_mem.2]
      have : y ∈ Set.Ioo c₀ d₀ ∩ sumSet r k := ⟨hy_mem, hy⟩
      rw [h_disj₀] at this
      exact this

/-- Unit 177: PutnamBench.putnam_1994_a5 (Putnam 1994 A5). Prove exactly this statement; do not change it. -/
theorem proof (r : ℕ → ℝ)
  (S : Set ℝ)
  (rpos : ∀ n, r n > 0)
  (rlim : Tendsto r atTop (𝓝 0))
  (hS : S = {x | ∃ i : Fin 1994 → ℕ, (∀ j k : Fin 1994, j < k → i j < i k) ∧ (x = ∑ j : Fin 1994, r (i j))}) :
  ∀ a b : ℝ, a < b → (∃ c d : ℝ, a ≤ c ∧ c < d ∧ d ≤ b ∧ (Set.Ioo c d) ∩ S = ∅) := by
  rw [hS]
  exact nowhere_dense_sumSet r rpos rlim 1994

end Thsis.Unit177
