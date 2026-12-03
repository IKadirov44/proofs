import Statements.PutnamBench.Putnam1995A1

open PutnamBench

namespace Thsis.Unit182

/-- Unit 182: PutnamBench.putnam_1995_a1 (Putnam 1995 A1). Prove exactly this statement; do not change it. -/
theorem proof (S : Set ℝ)
(hS : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S)
(T U : Set ℝ)
(hsub : T ⊆ S ∧ U ⊆ S)
(hunion : T ∪ U = S)
(hdisj : T ∩ U = ∅)
(hT3 : ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, a * b * c ∈ T)
(hU3 : ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, a * b * c ∈ U)
: (∀ a ∈ T, ∀ b ∈ T, a * b ∈ T) ∨ (∀ a ∈ U, ∀ b ∈ U, a * b ∈ U) := by
  by_contra! h
  rcases h with ⟨⟨a, ha, b, hb, hab⟩, ⟨c, hc, d, hd, hcd⟩⟩
  have hab_S : a * b ∈ S := hS a (hsub.1 ha) b (hsub.1 hb)
  have hcd_S : c * d ∈ S := hS c (hsub.2 hc) d (hsub.2 hd)
  have hab_U : a * b ∈ U := by
    rw [← hunion] at hab_S
    exact hab_S.resolve_left hab
  have hcd_T : c * d ∈ T := by
    rw [← hunion] at hcd_S
    exact hcd_S.resolve_right hcd
  have h_in_T : a * b * (c * d) ∈ T := hT3 a ha b hb (c * d) hcd_T
  have h_in_U : a * b * c * d ∈ U := hU3 (a * b) hab_U c hc d hd
  rw [mul_assoc] at h_in_U
  have h_empty : a * b * (c * d) ∈ (∅ : Set ℝ) := by
    rw [← hdisj]
    exact ⟨h_in_T, h_in_U⟩
  exact h_empty

end Thsis.Unit182
