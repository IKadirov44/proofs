import Statements.PutnamBench.Putnam1962B2

open MeasureTheory
open PutnamBench

namespace Thsis.Unit6

/-- Unit 6: PutnamBench.putnam_1962_b2 (Putnam 1962 B2). Prove exactly this statement; do not change it. -/
theorem proof : ∃ f : ℝ → Set ℕ+, ∀ a b : ℝ, a < b → f a ⊂ f b := by
  let g : ℚ → ℕ+ := fun q => ⟨Encodable.encode q + 1, Nat.succ_pos _⟩
  have hg : Function.Injective g := by
    intro q₁ q₂ h
    have h' : Encodable.encode q₁ + 1 = Encodable.encode q₂ + 1 := congrArg Subtype.val h
    exact Encodable.encode_injective (Nat.succ.inj h')
  refine ⟨fun x => { n : ℕ+ | ∃ q : ℚ, (q : ℝ) < x ∧ g q = n }, fun a b hab => ?_⟩
  rw [Set.ssubset_iff_subset_ne]
  refine ⟨?_, ?_⟩
  · rintro n ⟨q, hq, rfl⟩
    exact ⟨q, lt_trans hq hab, rfl⟩
  · intro heq
    obtain ⟨q, haq, hqb⟩ := exists_rat_btwn hab
    have hmem_b : g q ∈ { n : ℕ+ | ∃ q' : ℚ, (q' : ℝ) < b ∧ g q' = n } := ⟨q, hqb, rfl⟩
    dsimp only at heq
    rw [← heq] at hmem_b
    rcases hmem_b with ⟨q', hq'a, hqq'⟩
    have := hg hqq'
    subst this
    linarith

end Thsis.Unit6

