import Statements.PutnamBench.Putnam1965B5

open EuclideanGeometry Topology Filter Complex SimpleGraph.Walk
open PutnamBench

namespace Thsis.Unit31

/-- Unit 31: PutnamBench.putnam_1965_b5 (Putnam 1965 B5). Prove exactly this statement; do not change it. -/
theorem proof {K : Type*}
[Fintype K]
(V E : ℕ)
(hV : V = Nat.card K)
(hE: 4*E ≤ V^2)
: ∃ G : SimpleGraph K, G.edgeSet.ncard = E ∧ ∀ a : K, ∀ w : G.Walk a a, w.length ≠ 3 := by
  classical
  have hV_card : V = Fintype.card K := by
    rw [hV, Nat.card_eq_fintype_card]
  let m : ℕ := V / 2
  let n : ℕ := V - m
  have hmn_sum : m + n = V := Nat.add_sub_of_le (Nat.div_le_self V 2)
  have hE_le : E ≤ m * n := by
    have h4mn : 4 * (m * n) ≤ V ^ 2 ∧ V ^ 2 ≤ 4 * (m * n) + 1 := by
      have hdiv : V = 2 * m + V % 2 := (Nat.div_add_mod V 2).symm
      have hmod : V % 2 < 2 := Nat.mod_lt V (by omega)
      have hn_eq : n = m + V % 2 := by omega
      by_cases hmod0 : V % 2 = 0
      · rw [hmod0] at hdiv hn_eq
        rw [hdiv, hn_eq]
        constructor <;> ring_nf <;> omega
      · have hmod1 : V % 2 = 1 := by omega
        rw [hmod1] at hdiv hn_eq
        rw [hdiv, hn_eq]
        constructor <;> ring_nf <;> omega
    omega
  let e : K ≃ Fin V := Fintype.equivFinOfCardEq hV_card.symm
  let B : SimpleGraph K :=
    { Adj := fun x y => ((e x).val < m ∧ m ≤ (e y).val) ∨ (m ≤ (e x).val ∧ (e y).val < m)
      symm := ⟨by
        intro x y h
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr ⟨h2, h1⟩
        · exact Or.inl ⟨h2, h1⟩⟩
      loopless := ⟨by
        intro x h
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega⟩ }
  let φ : Fin m × Fin n → Sym2 K := fun ⟨i, j⟩ =>
    s(e.symm ⟨i.val, by omega⟩, e.symm ⟨m + j.val, by omega⟩)
  have hφ_inj : Function.Injective φ := by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
    dsimp [φ] at h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hi : i₁.val = i₂.val := by
        have := congr_arg (fun x => (e x).val) h1
        simpa using this
      have hj : j₁.val = j₂.val := by
        have := congr_arg (fun x => (e x).val) h2
        simp only [Equiv.apply_symm_apply] at this
        omega
      ext <;> assumption
    · exfalso
      have h1' := congr_arg (fun x => (e x).val) h1
      simp only [Equiv.apply_symm_apply] at h1'
      omega
  have hφ_mem : ∀ p : Fin m × Fin n, φ p ∈ B.edgeFinset := by
    rintro ⟨i, j⟩
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    dsimp [φ, B]
    left
    simp only [Equiv.apply_symm_apply]
    exact ⟨i.isLt, Nat.le_add_right m j.val⟩
  have hcard_le : m * n ≤ B.edgeFinset.card := by
    calc m * n = (Finset.univ : Finset (Fin m × Fin n)).card := by simp
      _ ≤ B.edgeFinset.card :=
        Finset.card_le_card_of_injOn φ (fun p _ => hφ_mem p) (fun p _ q _ h => hφ_inj h)
  obtain ⟨s, hs_sub, hs_card⟩ := Finset.exists_subset_card_eq (hE_le.trans hcard_le)
  refine ⟨SimpleGraph.fromEdgeSet (s : Set (Sym2 K)), ?_, ?_⟩
  · have hno_diag : ∀ z ∈ s, ¬z.IsDiag := by
      intro z hz
      have hzB := hs_sub hz
      rw [SimpleGraph.mem_edgeFinset] at hzB
      exact B.not_isDiag_of_mem_edgeSet hzB
    have hedge : (SimpleGraph.fromEdgeSet (s : Set (Sym2 K))).edgeSet = (s : Set (Sym2 K)) := by
      rw [SimpleGraph.edgeSet_fromEdgeSet]
      ext z
      simp only [Set.mem_sdiff, Finset.mem_coe, and_iff_left_iff_imp]
      exact hno_diag z
    rw [hedge, Set.ncard_coe_finset, hs_card]
  · intro a w hlen
    have hadj : ∀ {x y : K}, (SimpleGraph.fromEdgeSet (s : Set (Sym2 K))).Adj x y → B.Adj x y := by
      intro x y hxy
      rw [SimpleGraph.fromEdgeSet_adj] at hxy
      have hxys : s(x, y) ∈ s := hxy.1
      have hxyB := hs_sub hxys
      rwa [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hxyB
    cases w with
    | nil => simp at hlen
    | @cons _ b _ h1 w1 =>
      cases w1 with
      | nil => simp at hlen
      | @cons _ c _ h2 w2 =>
        cases w2 with
        | nil => simp at hlen
        | @cons _ d _ h3 w3 =>
          cases w3 with
          | nil =>
            have hb1 := hadj h1
            have hb2 := hadj h2
            have hb3 := hadj h3
            dsimp [B] at hb1 hb2 hb3
            omega
          | cons _ _ => simp at hlen

end Thsis.Unit31
