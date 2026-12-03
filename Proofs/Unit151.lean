import Statements.PutnamBench.Putnam1988B1

open Set Filter Topology
open PutnamBench

namespace Thsis.Unit151

/-- Unit 151: PutnamBench.putnam_1988_b1 (Putnam 1988 B1). Prove exactly this statement; do not change it. -/
theorem proof : ∀ a ≥ 2, ∀ b ≥ 2, ∃ x y z : ℤ, x > 0 ∧ y > 0 ∧ z > 0 ∧ a * b = x * y + x * z + y * z + 1 := by
  intro a ha b hb
  refine ⟨a - 1, b - 1, 1, by omega, by omega, by omega, by ring⟩

end Thsis.Unit151
