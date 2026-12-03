import Statements.PutnamBench.Putnam1978A4

open Set
open PutnamBench

namespace Thsis.Unit118

/-- Unit 118: PutnamBench.putnam_1978_a4 (Putnam 1978 A4). Prove exactly this statement; do not change it. -/
theorem proof (bypass : (S : Type) → [inst : Mul S] → Prop)
(hbypass : bypass = fun S [Mul S] ↦ ∀ a b c d : S, (a * b) * (c * d) = a * d)
: ((∀ (S : Type) (_ : Mul S), bypass S → ∀ a b c : S, a * b = c → (c * c = c ∧ ∀ d : S, a * d = c * d))
  ∧ (∃ (S : Type) (_ : Mul S) (_ : Fintype S), bypass S ∧ (∀ a : S, a * a = a) ∧ (∃ a b : S, a * b = a ∧ a ≠ b) ∧ (∃ a b : S, a * b ≠ a))) := by
  subst hbypass
  constructor
  · intro S _ hb a b c hab
    have hcc : c * c = c := by
      calc c * c = (a * b) * (a * b) := by rw [hab]
        _ = a * b := hb a b a b
        _ = c := hab
    refine ⟨hcc, fun d => ?_⟩
    calc a * d = (a * b) * (c * d) := (hb a b c d).symm
      _ = c * (c * d) := by rw [hab]
      _ = (c * c) * (c * d) := by rw [hcc]
      _ = c * d := hb c c c d
  · refine ⟨Fin 2 × Fin 2, ⟨fun p q => (p.1, q.2)⟩, inferInstance, ?_, ?_, ?_, ?_⟩
    · intro a b c d
      rfl
    · intro a
      rfl
    · refine ⟨(0, 0), (1, 0), rfl, ?_⟩
      decide
    · refine ⟨(0, 0), (0, 1), ?_⟩
      decide

end Thsis.Unit118
