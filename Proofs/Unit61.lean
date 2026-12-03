import Statements.PutnamBench.Putnam1968B6

open Finset Polynomial Topology Filter Metric
open PutnamBench

namespace Thsis.Unit61

private lemma continuous_rat_cast_real : Continuous (Rat.cast : ℚ → ℝ) := by
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨ε, hε, fun y hy => ?_⟩
  rw [Real.dist_eq, ← Rat.dist_eq]
  exact hy

private lemma exists_not_mem_compact_ball (K : Set ℚ) (hK : IsCompact K) (n : ℕ) :
    ∃ x : ℚ, |(x : ℝ)| < 1 / ((n : ℝ) + 1) ∧ x ∉ K := by
  by_contra hall
  push Not at hall
  let α : ℝ := Real.sqrt 2 / (2 * ((n : ℝ) + 1))
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hα_pos : 0 < α := by
    dsimp [α]
    positivity
  have hα_lt : α < 1 / ((n : ℝ) + 1) := by
    dsimp [α]
    have hsqrt2_lt : Real.sqrt 2 < 2 := by
      have h1 : (2 : ℝ) < 2 ^ 2 := by norm_num
      exact (Real.sqrt_lt' (by norm_num)).mpr h1
    rw [div_lt_div_iff₀ (by positivity) hn_pos]
    nlinarith
  have hα_ne : ∀ q : ℚ, (q : ℝ) ≠ α := by
    intro q hq
    have hmul : ((q * (2 * ((n : ℚ) + 1)) : ℚ) : ℝ) = Real.sqrt 2 := by
      push_cast
      rw [hq]
      dsimp [α]
      field_simp [ne_of_gt hn_pos]
    exact irrational_sqrt_two ⟨q * (2 * ((n : ℚ) + 1)), hmul⟩
  let U : ℕ → Set ℚ := fun k => {y : ℚ | 1 / ((k : ℝ) + 1) < |(y : ℝ) - α|}
  have hU_open : ∀ k : ℕ, IsOpen (U k) := by
    intro k
    have hcont : Continuous (fun y : ℚ => |(y : ℝ) - α|) :=
      (continuous_rat_cast_real.sub continuous_const).abs
    exact isOpen_Ioi.preimage hcont
  have hcover : K ⊆ ⋃ k : ℕ, U k := by
    intro y _
    have hpos : 0 < |(y : ℝ) - α| := abs_pos.mpr (sub_ne_zero.mpr (hα_ne y))
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hpos
    exact Set.mem_iUnion.mpr ⟨k, hk⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover U hU_open hcover
  let M : ℕ := t.sup id
  have hfar : ∀ y ∈ K, 1 / ((M : ℝ) + 1) < |(y : ℝ) - α| := by
    intro y hy
    have hyU := ht hy
    simp only [Set.mem_iUnion, exists_prop] at hyU
    obtain ⟨k, hkt, hyk⟩ := hyU
    have hkM : k ≤ M := Finset.le_sup (f := id) hkt
    have hle : 1 / ((M : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) := by
      gcongr
    exact lt_of_le_of_lt hle hyk
  let lo : ℝ := max 0 (α - 1 / ((M : ℝ) + 1))
  let hi : ℝ := min (1 / ((n : ℝ) + 1)) (α + 1 / ((M : ℝ) + 1))
  have hlo_lt_hi : lo < hi := by
    have hM_pos : (0 : ℝ) < 1 / ((M : ℝ) + 1) := by positivity
    dsimp [lo, hi]
    simp only [max_lt_iff, lt_min_iff]
    refine ⟨⟨by positivity, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  obtain ⟨x, hxlo, hxhi⟩ := exists_rat_btwn hlo_lt_hi
  have hx_pos : (0 : ℝ) < (x : ℝ) := lt_of_le_of_lt (le_max_left _ _) hxlo
  have hx_lt : (x : ℝ) < 1 / ((n : ℝ) + 1) := lt_of_lt_of_le hxhi (min_le_left _ _)
  have hx_abs : |(x : ℝ)| < 1 / ((n : ℝ) + 1) := by
    rwa [abs_of_pos hx_pos]
  have hxK : x ∈ K := hall x hx_abs
  have hx_far : 1 / ((M : ℝ) + 1) < |(x : ℝ) - α| := hfar x hxK
  have hx_close : |(x : ℝ) - α| < 1 / ((M : ℝ) + 1) := by
    rw [abs_lt]
    have h1 : α - 1 / ((M : ℝ) + 1) < (x : ℝ) := lt_of_le_of_lt (le_max_right _ _) hxlo
    have h2 : (x : ℝ) < α + 1 / ((M : ℝ) + 1) := lt_of_lt_of_le hxhi (min_le_right _ _)
    constructor <;> linarith
  linarith

/-- Unit 61: PutnamBench.putnam_1968_b6 (Putnam 1968 B6). Prove exactly this statement; do not change it. -/
theorem proof : ¬∃ K : ℕ → Set ℚ, (∀ n : ℕ, IsCompact (K n)) ∧ (∀ S : Set ℚ, IsCompact S → ∃ n : ℕ, S ⊆ K n) := by
  rintro ⟨K, hK_comp, hK_univ⟩
  have hex : ∀ n : ℕ, ∃ x : ℚ, |(x : ℝ)| < 1 / ((n : ℝ) + 1) ∧ x ∉ K n :=
    fun n => exists_not_mem_compact_ball (K n) (hK_comp n) n
  choose x hx_abs hx_notmem using hex
  have hx_tendsto : Tendsto x atTop (nhds (0 : ℚ)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn => ?_⟩
    rw [Rat.dist_eq, Rat.cast_zero, sub_zero]
    have hle : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
    exact lt_trans (hx_abs n) (lt_of_le_of_lt hle hN)
  let S : Set ℚ := insert 0 (Set.range x)
  have hS_comp : IsCompact S := hx_tendsto.isCompact_insert_range
  obtain ⟨n, hn⟩ := hK_univ S hS_comp
  have hmem : x n ∈ S := Set.mem_insert_of_mem 0 (Set.mem_range_self n)
  exact hx_notmem n (hn hmem)

end Thsis.Unit61
