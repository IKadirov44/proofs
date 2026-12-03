import Statements.PutnamBench.Putnam1970B3

open Metric Set EuclideanGeometry Filter Topology
open PutnamBench

namespace Thsis.Unit75

/-- Unit 75: PutnamBench.putnam_1970_b3 (Putnam 1970 B3). Prove exactly this statement; do not change it. -/
theorem proof (S : Set (ℝ × ℝ))
(a b : ℝ)
(hab : a < b)
(hS : ∀ s ∈ S, s.1 ∈ Ioo a b)
(hSclosed : IsClosed S)
: IsClosed {y | ∃ x : ℝ, ⟨x,y⟩ ∈ S} := by
  rw [← isSeqClosed_iff_isClosed]
  intro y y₀ hy hytend
  choose x hx using hy
  have hx_Icc : ∀ n : ℕ, x n ∈ Icc a b := fun n =>
    Ioo_subset_Icc_self (hS (x n, y n) (hx n))
  obtain ⟨x₀, _, φ, hφ_mono, hxφ⟩ := isCompact_Icc.tendsto_subseq hx_Icc
  have hyφ : Tendsto (y ∘ φ) atTop (𝓝 y₀) := hytend.comp hφ_mono.tendsto_atTop
  have hxyφ : Tendsto (fun k => (x (φ k), y (φ k))) atTop (𝓝 (x₀, y₀)) :=
    hxφ.prodMk_nhds hyφ
  have hmem : (x₀, y₀) ∈ S :=
    hSclosed.mem_of_tendsto hxyφ (Eventually.of_forall fun k => hx (φ k))
  exact ⟨x₀, hmem⟩

end Thsis.Unit75
