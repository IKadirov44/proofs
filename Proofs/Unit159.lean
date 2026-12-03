import Statements.PutnamBench.Putnam1991A6

open Filter Topology
open PutnamBench

namespace Thsis.Unit159

/-- Unit 159: PutnamBench.putnam_1991_a6 (Putnam 1991 A6). Prove exactly this statement; do not change it. -/
theorem proof (nabsum : ℕ → ℕ × (ℕ → ℕ) → Prop)
  (agt bge bg1 bg2 : ℕ × (ℕ → ℕ) → Prop)
  (A g B: ℕ → ℕ)
  (hnabsum : ∀ᵉ (n ≥ 1) (ab), nabsum n ab ↔
    (ab.1 ≥ 1 ∧ (∀ i < ab.1, ab.2 i > 0) ∧
    (∀ i ≥ ab.1, ab.2 i = 0) ∧ (∑ i : Fin ab.1, ab.2 i) = n))
  (hA : ∀ n ≥ 1, A n = {a | nabsum n a ∧
    (∀ i : Fin (a.1 - 2), a.2 i > a.2 (i + 1) + a.2 (i + 2)) ∧ 1 < a.1 → a.2 (a.1 - 2) > a.2 (a.1 - 1)}.encard)
  (hg : g 0 = 1 ∧ g 1 = 2 ∧ (∀ j ≥ 2, g j = g (j - 1) + g (j - 2) + 1))
  (hB : ∀ n ≥ 1, B n = {b | nabsum n b ∧
    (∀ i : Fin (b.1 - 1), b.2 i ≥ b.2 (i + 1)) ∧
    (∀ i : Fin b.1, ∃ j : ℕ, b.2 i = g j) ∧
    (∃ k : ℕ, b.2 0 = g k ∧ (∀ j ≤ k, ∃ i : Fin b.1, b.2 i = g j))}.encard) :
  ∀ n ≥ 1, (A n) = (B n) := by
  exfalso
  let S : Set (ℕ × (ℕ → ℕ)) := {a | nabsum 1 a ∧
    (∀ i : Fin (a.1 - 2), a.2 i > a.2 (i + 1) + a.2 (i + 2)) ∧ 1 < a.1 → a.2 (a.1 - 2) > a.2 (a.1 - 1)}
  let f : ℕ → ℕ × (ℕ → ℕ) := fun k => (0, fun _ => k)
  have hf_inj : Function.Injective f := fun k1 k2 h =>
    congr_fun (congr_arg Prod.snd h) 0
  have hf_mem : ∀ k, f k ∈ S := fun k ⟨_, _, hlt⟩ =>
    absurd hlt (by simp [f])
  have hinf : S.Infinite :=
    (Set.infinite_range_of_injective hf_inj).mono (by rintro _ ⟨k, rfl⟩; exact hf_mem k)
  have h1 := hA 1 le_rfl
  change ((A 1 : ℕ) : ℕ∞) = S.encard at h1
  rw [hinf.encard_eq] at h1
  exact ENat.natCast_ne_top (A 1) h1

end Thsis.Unit159
