import Statements.PutnamBench.Putnam1973A6

open Nat Set MeasureTheory Topology Filter
open PutnamBench

namespace Thsis.Unit97

/-- Unit 97: PutnamBench.putnam_1973_a6 (Putnam 1973 A6). Prove exactly this statement; do not change it. -/
theorem proof (nint : ℕ → (Fin 7 → (ℝ × ℝ)) → ℕ)
(h_nint : nint = fun n lines => {p : ℝ × ℝ | ∃! S : Set (Fin 7), S.ncard = n ∧ p ∈ ⋂ i ∈ S, {pts | pts.2 = (lines i).1 * pts.1 + (lines i).2}}.ncard)
: ¬ ∃ lines : Fin 7 → (ℝ × ℝ), (∀ i j : Fin 7, i ≠ j → lines i ≠ lines j) ∧ nint 3 lines ≥ 6 ∧ nint 2 lines ≥ 4 := by
  classical
  rintro ⟨lines, hdist, h3, h2⟩
  let onLine (p : ℝ × ℝ) (i : Fin 7) : Prop := p.2 = (lines i).1 * p.1 + (lines i).2
  have two_lines : ∀ {i j : Fin 7} {p q : ℝ × ℝ},
      i ≠ j → onLine p i → onLine p j → onLine q i → onLine q j → p = q := by
    intro i j p q hij hpi hpj hqi hqj
    have h1 : p.2 - q.2 = (lines i).1 * (p.1 - q.1) := by dsimp [onLine] at hpi hqi; linarith
    have h2' : p.2 - q.2 = (lines j).1 * (p.1 - q.1) := by dsimp [onLine] at hpj hqj; linarith
    by_cases hx : p.1 = q.1
    · have hy : p.2 = q.2 := by dsimp [onLine] at hpi hqi; rw [hx] at hpi; linarith
      exact Prod.ext hx hy
    · have hm : (lines i).1 = (lines j).1 := by
        have hmul : ((lines i).1 - (lines j).1) * (p.1 - q.1) = 0 := by linarith
        rcases mul_eq_zero.mp hmul with h | h
        · linarith
        · exact absurd (sub_eq_zero.mp h) hx
      have hb : (lines i).2 = (lines j).2 := by
        dsimp [onLine] at hpi hpj
        rw [hm] at hpi
        linarith
      exact absurd (Prod.ext hm hb) (hdist i j hij)
  let A (n : ℕ) : Set (ℝ × ℝ) :=
    {p | ∃! S : Set (Fin 7), S.ncard = n ∧ p ∈ ⋂ i ∈ S, {pts | pts.2 = (lines i).1 * pts.1 + (lines i).2}}
  have hmem_onLine : ∀ {p : ℝ × ℝ} {S : Set (Fin 7)},
      (p ∈ ⋂ i ∈ S, {pts | pts.2 = (lines i).1 * pts.1 + (lines i).2}) ↔ ∀ i ∈ S, onLine p i := by
    intro p S
    simp [onLine]
  have hA3_eq : (A 3).ncard = nint 3 lines := by rw [h_nint]
  have hA2_eq : (A 2).ncard = nint 2 lines := by rw [h_nint]
  let pairs (p : ℝ × ℝ) : Finset (Finset (Fin 7)) :=
    (Finset.univ.filter (fun i => onLine p i)).powersetCard 2
  have hpairs_disj : ∀ {p q : ℝ × ℝ}, p ≠ q → Disjoint (pairs p) (pairs q) := by
    intro p q hpq
    rw [Finset.disjoint_left]
    intro s hsp hsq
    rw [Finset.mem_powersetCard] at hsp hsq
    obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (by omega : 1 < s.card)
    have hpi : onLine p i := (Finset.mem_filter.mp (hsp.1 hi)).2
    have hpj : onLine p j := (Finset.mem_filter.mp (hsp.1 hj)).2
    have hqi : onLine q i := (Finset.mem_filter.mp (hsq.1 hi)).2
    have hqj : onLine q j := (Finset.mem_filter.mp (hsq.1 hj)).2
    exact hpq (two_lines hij hpi hpj hqi hqj)
  have hA3_card : ∀ p ∈ A 3, 3 ≤ (pairs p).card := by
    rintro p ⟨S, ⟨hSc, hSp⟩, _⟩
    rw [hmem_onLine] at hSp
    have hsub : S.toFinset.powersetCard 2 ⊆ pairs p := by
      apply Finset.powersetCard_mono
      intro i hi
      rw [Set.mem_toFinset] at hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hSp i hi⟩
    have hcard : (S.toFinset.powersetCard 2).card = 3 := by
      have hSc' : S.toFinset.card = 3 := by rw [← Set.ncard_coe_finset, Set.coe_toFinset]; exact hSc
      rw [Finset.card_powersetCard, hSc']
      decide
    rw [← hcard]
    exact Finset.card_le_card hsub
  have hA2_card : ∀ p ∈ A 2, 1 ≤ (pairs p).card := by
    rintro p ⟨S, ⟨hSc, hSp⟩, _⟩
    rw [hmem_onLine] at hSp
    have hsub : S.toFinset.powersetCard 2 ⊆ pairs p := by
      apply Finset.powersetCard_mono
      intro i hi
      rw [Set.mem_toFinset] at hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hSp i hi⟩
    have hcard : (S.toFinset.powersetCard 2).card = 1 := by
      have hSc' : S.toFinset.card = 2 := by rw [← Set.ncard_coe_finset, Set.coe_toFinset]; exact hSc
      rw [Finset.card_powersetCard, hSc']
      decide
    rw [← hcard]
    exact Finset.card_le_card hsub
  have hA3_disj_A2 : Disjoint (A 3) (A 2) := by
    rw [Set.disjoint_left]
    rintro p ⟨S3, ⟨hS3c, hS3p⟩, _⟩ ⟨S2, ⟨_, hS2p⟩, hS2u⟩
    rw [hmem_onLine] at hS3p
    have hcard : (S3.toFinset.powersetCard 2).card = 3 := by
      have hS3c' : S3.toFinset.card = 3 := by rw [← Set.ncard_coe_finset, Set.coe_toFinset]; exact hS3c
      rw [Finset.card_powersetCard, hS3c']
      decide
    obtain ⟨T1, hT1, T2, hT2, hT12⟩ := Finset.one_lt_card.mp (by omega : 1 < (S3.toFinset.powersetCard 2).card)
    rw [Finset.mem_powersetCard] at hT1 hT2
    have hT1_eq : (T1 : Set (Fin 7)) = S2 := by
      apply hS2u
      refine ⟨?_, ?_⟩
      · rw [Set.ncard_coe_finset, hT1.2]
      · rw [hmem_onLine]
        intro i hi
        exact hS3p i (Set.mem_toFinset.mp (hT1.1 hi))
    have hT2_eq : (T2 : Set (Fin 7)) = S2 := by
      apply hS2u
      refine ⟨?_, ?_⟩
      · rw [Set.ncard_coe_finset, hT2.2]
      · rw [hmem_onLine]
        intro i hi
        exact hS3p i (Set.mem_toFinset.mp (hT2.1 hi))
    exact hT12 (Finset.coe_injective (hT1_eq.trans hT2_eq.symm))
  have h_fin : (A 3 ∪ A 2).Finite := by
    have hne : ∀ p : ↑(A 3 ∪ A 2), (pairs p.1).Nonempty := by
      rintro ⟨p, hp | hp⟩
      · exact Finset.card_pos.mp (lt_of_lt_of_le (by norm_num) (hA3_card p hp))
      · exact Finset.card_pos.mp (lt_of_lt_of_le (by norm_num) (hA2_card p hp))
    let f : ↑(A 3 ∪ A 2) → Finset (Fin 7) := fun p => (hne p).choose
    have hf_inj : Function.Injective f := by
      intro p q hpq
      by_contra hne_pq
      have hp_mem : f p ∈ pairs p.1 := (hne p).choose_spec
      have hq_mem : f q ∈ pairs q.1 := (hne q).choose_spec
      rw [hpq] at hp_mem
      have hdisj := hpairs_disj (fun h => hne_pq (Subtype.ext h))
      exact Finset.disjoint_left.mp hdisj hp_mem hq_mem
    have : Finite ↑(A 3 ∪ A 2) := Finite.of_injective f hf_inj
    exact Set.toFinite (A 3 ∪ A 2)
  have hA3_fin : (A 3).Finite := h_fin.subset Set.subset_union_left
  have hA2_fin : (A 2).Finite := h_fin.subset Set.subset_union_right
  let F3 := hA3_fin.toFinset
  let F2 := hA2_fin.toFinset
  have hF_disj : Disjoint F3 F2 := by
    rw [Finset.disjoint_left]
    intro p hp3 hp2
    exact Set.disjoint_left.mp hA3_disj_A2 (hA3_fin.mem_toFinset.mp hp3) (hA2_fin.mem_toFinset.mp hp2)
  have hU_sub : (F3 ∪ F2).biUnion pairs ⊆ (Finset.univ : Finset (Fin 7)).powersetCard 2 := by
    intro s hs
    rw [Finset.mem_biUnion] at hs
    obtain ⟨p, _, hsp⟩ := hs
    rw [Finset.mem_powersetCard] at hsp ⊢
    exact ⟨Finset.subset_univ s, hsp.2⟩
  have hU_card_le : ((F3 ∪ F2).biUnion pairs).card ≤ 21 := by
    calc ((F3 ∪ F2).biUnion pairs).card
        ≤ ((Finset.univ : Finset (Fin 7)).powersetCard 2).card := Finset.card_le_card hU_sub
      _ = 21 := by simp [Finset.card_powersetCard]; decide
  have hU_card_eq : ((F3 ∪ F2).biUnion pairs).card = ∑ p ∈ F3 ∪ F2, (pairs p).card :=
    Finset.card_biUnion fun p _ q _ hpq => hpairs_disj hpq
  have hsum_split : ∑ p ∈ F3 ∪ F2, (pairs p).card = ∑ p ∈ F3, (pairs p).card + ∑ p ∈ F2, (pairs p).card :=
    Finset.sum_union hF_disj
  have hsum3 : 3 * F3.card ≤ ∑ p ∈ F3, (pairs p).card := by
    calc 3 * F3.card
        = ∑ _p ∈ F3, 3 := by simp [mul_comm]
      _ ≤ ∑ p ∈ F3, (pairs p).card := Finset.sum_le_sum fun p hp =>
          hA3_card p (hA3_fin.mem_toFinset.mp hp)
  have hsum2 : F2.card ≤ ∑ p ∈ F2, (pairs p).card := by
    calc F2.card
        = ∑ _p ∈ F2, 1 := by simp
      _ ≤ ∑ p ∈ F2, (pairs p).card := Finset.sum_le_sum fun p hp =>
          hA2_card p (hA2_fin.mem_toFinset.mp hp)
  have hF3_eq : F3.card = nint 3 lines := by
    rw [← Set.ncard_eq_toFinset_card (A 3) hA3_fin, hA3_eq]
  have hF2_eq : F2.card = nint 2 lines := by
    rw [← Set.ncard_eq_toFinset_card (A 2) hA2_fin, hA2_eq]
  omega

end Thsis.Unit97

