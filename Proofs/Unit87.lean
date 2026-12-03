import Statements.PutnamBench.Putnam1972A2

open EuclideanGeometry Filter Topology Set
open PutnamBench

namespace Thsis.Unit87

/-- Unit 87: PutnamBench.putnam_1972_a2 (Putnam 1972 A2). Prove exactly this statement; do not change it. -/
theorem proof : (∀ (S : Type*) (_ : Mul S), (∀ x y : S, x * (x * y) = y ∧ ((y * x) * x) = y) → (∀ x y : S, x * y = y * x)) ∧ ∃ (S : Type*) (_ : Mul S), (∀ x y : S, x * (x * y) = y ∧ ((y * x) * x) = y) ∧ ¬(∀ x y z : S, x * (y * z) = (x * y) * z) := by
  constructor
  · intro S _ h x y
    have h1 : (x * y) * y = x := (h y x).2
    have h2 : (x * y) * ((x * y) * y) = y := (h (x * y) y).1
    rw [h1] at h2
    have h3 : ((x * y) * x) * x = x * y := (h x (x * y)).2
    rw [h2] at h3
    exact h3.symm
  · refine ⟨ULift ℤ, ⟨fun x y => ULift.up (-x.down - y.down)⟩, ?_, ?_⟩
    · intro ⟨x⟩ ⟨y⟩
      exact ⟨congr_arg ULift.up (by dsimp [HMul.hMul, Mul.mul]; omega),
        congr_arg ULift.up (by dsimp [HMul.hMul, Mul.mul]; omega)⟩
    · intro h
      have h012 := congr_arg ULift.down (h (ULift.up 0) (ULift.up 1) (ULift.up 2))
      dsimp [HMul.hMul, Mul.mul] at h012
      omega

end Thsis.Unit87
