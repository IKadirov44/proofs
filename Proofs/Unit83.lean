import Statements.PutnamBench.Putnam1971B1

open Set MvPolynomial
open PutnamBench

namespace Thsis.Unit83

/-- Unit 83: PutnamBench.putnam_1971_b1 (Putnam 1971 B1). Prove exactly this statement; do not change it. -/
theorem proof (S : Type*) [Mul S]
(hself : ∀ x : S, x * x = x)
(h2 : ∀ x y z : S, (x * y) * z = (y * z) * x)
: (∀ x y z : S, (x * y) * z = x * (y * z)) ∧ (∀ x y : S, x * y = y * x) := by
  have h_abb : ∀ a b : S, (a * b) * b = b * a := by
    intro a b
    rw [h2 a b b, hself b]
  have h_aba : ∀ a b : S, (a * b) * a = a * b := by
    intro a b
    rw [h2 a b a, h_abb b a]
  have h_comm : ∀ x y : S, x * y = y * x := by
    intro x y
    calc x * y = (x * y) * (x * y) := (hself (x * y)).symm
      _ = ((x * y) * x) * y := (h2 (x * y) x y).symm
      _ = (x * y) * y := by rw [h_aba x y]
      _ = y * x := h_abb x y
  refine ⟨fun x y z => ?_, h_comm⟩
  rw [h2 x y z, h_comm (y * z) x]

end Thsis.Unit83
