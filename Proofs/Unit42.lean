import Statements.PutnamBench.Putnam1966B4

open Topology Filter
open PutnamBench

namespace Thsis.Unit42

/-- Unit 42: PutnamBench.putnam_1966_b4 (Putnam 1966 B4). Prove exactly this statement; do not change it. -/
theorem proof (m n : ℕ)
(S : Finset ℕ)
(hS : (∀ i ∈ S, i > 0) ∧ S.card = m * n + 1)
: ∃ T ⊆ S, (T.card = m + 1 ∧ ∀ j ∈ T, ∀ i ∈ T, i ≠ j → ¬(j ∣ i)) ∨ (T.card = n + 1 ∧ ∀ i ∈ T, ∀ j ∈ T, j < i → j ∣ i) := by
  have h_gen : ∀ n : ℕ, ∀ S : Finset ℕ, (∀ i ∈ S, i > 0) → m * n + 1 ≤ S.card →
      ∃ T ⊆ S, (T.card = m + 1 ∧ ∀ j ∈ T, ∀ i ∈ T, i ≠ j → ¬(j ∣ i)) ∨
        (T.card = n + 1 ∧ ∀ i ∈ T, ∀ j ∈ T, j < i → j ∣ i) := by
    intro n
    induction n with
    | zero =>
      intro S _ hcard
      have hne : S.Nonempty := Finset.card_pos.mp (by omega)
      rcases hne with ⟨x, hx⟩
      refine ⟨{x}, Finset.singleton_subset_iff.mpr hx, Or.inr ⟨Finset.card_singleton x, ?_⟩⟩
      intro i hi j hj hji
      simp only [Finset.mem_singleton] at hi hj
      omega
    | succ n ih =>
      intro S hpos hcard
      let M := S.filter (fun x => ∀ y ∈ S, y < x → ¬(y ∣ x))
      have hM_sub : M ⊆ S := Finset.filter_subset _ _
      by_cases hM_big : m + 1 ≤ M.card
      · obtain ⟨T, hTM, hT_card⟩ := Finset.exists_subset_card_eq hM_big
        refine ⟨T, hTM.trans hM_sub, Or.inl ⟨hT_card, ?_⟩⟩
        intro j hj i hi hij hdvd
        have hjS : j ∈ S := hM_sub (hTM hj)
        have hiM : i ∈ M := hTM hi
        rw [Finset.mem_filter] at hiM
        have hi_pos : 0 < i := hpos i (hM_sub (hTM hi))
        have hj_le_i : j ≤ i := Nat.le_of_dvd hi_pos hdvd
        have hj_lt_i : j < i := lt_of_le_of_ne hj_le_i hij.symm
        exact hiM.2 j hjS hj_lt_i hdvd
      · have hM_le : M.card ≤ m := by omega
        let S' := S \ M
        have hS'_sub : S' ⊆ S := Finset.sdiff_subset
        have hS'_pos : ∀ i ∈ S', i > 0 := fun i hi => hpos i (hS'_sub hi)
        have hS'_card : m * n + 1 ≤ S'.card := by
          have h1 : S'.card = S.card - M.card := by
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hM_sub]
          have h2 : m * (n + 1) + 1 = m * n + m + 1 := by ring
          omega
        obtain ⟨T', hT'S', hT'_res⟩ := ih S' hS'_pos hS'_card
        rcases hT'_res with ⟨hT'_card, hT'_anti⟩ | ⟨hT'_card, hT'_chain⟩
        · exact ⟨T', hT'S'.trans hS'_sub, Or.inl ⟨hT'_card, hT'_anti⟩⟩
        · have hT'_ne : T'.Nonempty := Finset.card_pos.mp (by omega)
          let x := T'.min' hT'_ne
          have hxT' : x ∈ T' := Finset.min'_mem T' hT'_ne
          have hxS' : x ∈ S' := hT'S' hxT'
          have hxS : x ∈ S := hS'_sub hxS'
          have hx_not_M : x ∉ M := (Finset.mem_sdiff.mp hxS').2
          have hx_ex : ∃ y ∈ S, y < x ∧ y ∣ x := by
            by_contra h_no
            push Not at h_no
            exact hx_not_M (Finset.mem_filter.mpr ⟨hxS, h_no⟩)
          rcases hx_ex with ⟨y, hyS, hyx, hydvd⟩
          have hy_not_T' : y ∉ T' := by
            intro hyT'
            have hxy : x ≤ y := Finset.min'_le T' y hyT'
            omega
          refine ⟨insert y T', Finset.insert_subset_iff.mpr ⟨hyS, hT'S'.trans hS'_sub⟩, Or.inr ⟨?_, ?_⟩⟩
          · rw [Finset.card_insert_of_notMem hy_not_T', hT'_card]
          · intro i hi j hj hji
            rcases Finset.mem_insert.mp hi with rfl | hiT' <;>
              rcases Finset.mem_insert.mp hj with rfl | hjT'
            · omega
            · have hxj : x ≤ j := Finset.min'_le T' j hjT'
              omega
            · have hxi : x ≤ i := Finset.min'_le T' i hiT'
              rcases eq_or_lt_of_le hxi with rfl | hxi_lt
              · exact hydvd
              · exact hydvd.trans (hT'_chain i hiT' x hxT' hxi_lt)
            · exact hT'_chain i hiT' j hjT' hji
  exact h_gen n S hS.1 (by rw [hS.2])

end Thsis.Unit42

