import Statements.PutnamBench.Putnam1964B2

open Set Function Filter Topology
open PutnamBench

namespace Thsis.Unit21

/-- Unit 21: PutnamBench.putnam_1964_b2 (Putnam 1964 B2). Prove exactly this statement; do not change it. -/
theorem proof (S : Type*) [Fintype S] [Nonempty S]
(P : Finset (Set S))
(hPP : ∀ T ∈ P, ∀ U ∈ P, T ∩ U ≠ ∅)
(hPS : ¬∃ T : Set S, T ∉ P ∧ (∀ U ∈ P, T ∩ U ≠ ∅))
: (P.card = 2 ^ (Fintype.card S - 1)) := by
  classical
  have hnot_both : ∀ T : Set S, ¬(T ∈ P ∧ Tᶜ ∈ P) := by
    intro T ⟨h1, h2⟩
    exact hPP T h1 Tᶜ h2 (Set.inter_compl_self T)
  have hor : ∀ T : Set S, T ∈ P ∨ Tᶜ ∈ P := by
    intro T
    by_contra h
    push Not at h
    rcases h with ⟨hT, hTc⟩
    have h1 : ∃ U ∈ P, T ∩ U = ∅ := by
      by_contra h1
      push Not at h1
      exact hPS ⟨T, hT, fun U hU => (h1 U hU).ne_empty⟩
    have h2 : ∃ U ∈ P, Tᶜ ∩ U = ∅ := by
      by_contra h2
      push Not at h2
      exact hPS ⟨Tᶜ, hTc, fun U hU => (h2 U hU).ne_empty⟩
    rcases h1 with ⟨U₁, hU₁, hTU₁⟩
    rcases h2 with ⟨U₂, hU₂, hTcU₂⟩
    apply hPP U₁ hU₁ U₂ hU₂
    ext x
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hx1 hx2
    by_cases hxT : x ∈ T
    · have : x ∈ T ∩ U₁ := ⟨hxT, hx1⟩
      rw [hTU₁] at this
      exact this
    · have : x ∈ Tᶜ ∩ U₂ := ⟨hxT, hx2⟩
      rw [hTcU₂] at this
      exact this
  let Q : Finset (Set S) := P.image compl
  have hQ_card : Q.card = P.card :=
    Finset.card_image_of_injective P compl_injective
  have hdisj : Disjoint P Q := by
    rw [Finset.disjoint_left]
    intro T hTP hTQ
    rcases Finset.mem_image.mp hTQ with ⟨U, hUP, rfl⟩
    exact hnot_both U ⟨hUP, hTP⟩
  have hunion : P ∪ Q = Finset.univ := by
    ext T
    simp only [Finset.mem_union, Finset.mem_univ, iff_true, Q, Finset.mem_image]
    rcases hor T with hT | hTc
    · exact Or.inl hT
    · exact Or.inr ⟨Tᶜ, hTc, compl_compl T⟩
  have htotal : P.card + P.card = 2 ^ Fintype.card S := by
    have h1 : (P ∪ Q).card = P.card + Q.card := Finset.card_union_of_disjoint hdisj
    rw [hunion, hQ_card, Finset.card_univ, Fintype.card_set] at h1
    exact h1.symm
  have hpos : 1 ≤ Fintype.card S := Fintype.card_pos
  have hpow : 2 ^ Fintype.card S = 2 ^ (Fintype.card S - 1) + 2 ^ (Fintype.card S - 1) := by
    have : Fintype.card S = (Fintype.card S - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ]
    ring
  omega

end Thsis.Unit21

