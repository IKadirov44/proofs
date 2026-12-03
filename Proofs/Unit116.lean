import Statements.PutnamBench.Putnam1978A1

open PutnamBench

namespace Thsis.Unit116

/-- Unit 116: PutnamBench.putnam_1978_a1 (Putnam 1978 A1). Prove exactly this statement; do not change it. -/
theorem proof (S T : Set ℤ)
(hS : S = {k | ∃ j : ℤ, 0 ≤ j ∧ j ≤ 33 ∧ k = 3 * j + 1})
(hT : T ⊆ S ∧ T.ncard = 20)
: (∃ m ∈ T, ∃ n ∈ T, m ≠ n ∧ m + n = 104) := by
  by_contra hnone
  push Not at hnone
  let S_fin : Finset ℤ := (Finset.range 34).image (fun j : ℕ => 3 * (j : ℤ) + 1)
  have hS_eq : S = (S_fin : Set ℤ) := by
    ext k
    rw [hS]
    simp only [Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_image, Finset.mem_range, S_fin]
    constructor
    · rintro ⟨j, hj0, hj33, rfl⟩
      refine ⟨j.toNat, ?_, ?_⟩
      · omega
      · have : (j.toNat : ℤ) = j := Int.toNat_of_nonneg hj0
        rw [this]
    · rintro ⟨j, hj34, rfl⟩
      exact ⟨(j : ℤ), Int.natCast_nonneg j, by omega, rfl⟩
  have hT_sub : T ⊆ (S_fin : Set ℤ) := hS_eq ▸ hT.1
  have hT_fin : T.Finite := S_fin.finite_toSet.subset hT_sub
  let T_fin : Finset ℤ := hT_fin.toFinset
  have hT_card : T_fin.card = 20 := by
    have := hT.2
    rw [Set.ncard_def, hT_fin.encard_eq_coe_toFinset_card] at this
    simpa [T_fin] using this
  have hT_fin_sub : T_fin ⊆ S_fin := by
    intro x hx
    have hxT : x ∈ T := hT_fin.mem_toFinset.mp hx
    exact hT_sub hxT
  let T' : Finset ℤ := (T_fin.erase 1).erase 52
  have hT'_card : 18 ≤ T'.card := by
    have h1 : T_fin.card - 1 ≤ (T_fin.erase 1).card := Finset.pred_card_le_card_erase
    have h2 : (T_fin.erase 1).card - 1 ≤ T'.card := Finset.pred_card_le_card_erase
    omega
  let S' : Finset ℤ := (S_fin.erase 1).erase 52
  have h1_in : (1 : ℤ) ∈ S_fin := by
    rw [Finset.mem_image]
    exact ⟨0, Finset.mem_range.mpr (by norm_num), by norm_num⟩
  have h52_in : (52 : ℤ) ∈ S_fin := by
    rw [Finset.mem_image]
    exact ⟨17, Finset.mem_range.mpr (by norm_num), by norm_num⟩
  have h52_in_erase : (52 : ℤ) ∈ S_fin.erase 1 :=
    Finset.mem_erase.mpr ⟨by norm_num, h52_in⟩
  have hS'_card : S'.card ≤ 32 := by
    have hS_card : S_fin.card ≤ 34 :=
      Finset.card_image_le.trans (by simp)
    have h1 : (S_fin.erase 1).card + 1 = S_fin.card := Finset.card_erase_add_one h1_in
    have h2 : S'.card + 1 = (S_fin.erase 1).card := Finset.card_erase_add_one h52_in_erase
    omega
  have hT'_sub_S' : T' ⊆ S' := by
    intro x hx
    have hx1 : x ≠ 52 := (Finset.mem_erase.mp hx).1
    have hx2 : x ∈ T_fin.erase 1 := (Finset.mem_erase.mp hx).2
    have hx3 : x ≠ 1 := (Finset.mem_erase.mp hx2).1
    have hx4 : x ∈ T_fin := (Finset.mem_erase.mp hx2).2
    exact Finset.mem_erase.mpr ⟨hx1, Finset.mem_erase.mpr ⟨hx3, hT_fin_sub hx4⟩⟩
  let f : ℤ → ℤ := fun x => 104 - x
  have himg_sub_S' : T'.image f ⊆ S' := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    have hxS' : x ∈ S' := hT'_sub_S' hx
    have hx52 : x ≠ 52 := (Finset.mem_erase.mp hxS').1
    have hx1 : x ≠ 1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hxS').2).1
    have hxS : x ∈ S_fin := (Finset.mem_erase.mp (Finset.mem_erase.mp hxS').2).2
    rcases Finset.mem_image.mp hxS with ⟨j, hj34, rfl⟩
    rw [Finset.mem_range] at hj34
    have hj0 : j ≠ 0 := by intro h; subst h; exact hx1 (by norm_num)
    have hj17 : j ≠ 17 := by intro h; subst h; exact hx52 (by norm_num)
    refine Finset.mem_erase.mpr ⟨by dsimp [f]; omega, Finset.mem_erase.mpr ⟨by dsimp [f]; omega, ?_⟩⟩
    rw [Finset.mem_image]
    refine ⟨34 - j, Finset.mem_range.mpr (by omega), ?_⟩
    have hj_le : j ≤ 34 := by omega
    have hcast : ((34 - j : ℕ) : ℤ) = 34 - (j : ℤ) := Int.ofNat_sub hj_le
    dsimp [f]
    rw [hcast]
    ring
  have hdisj : Disjoint T' (T'.image f) := by
    rw [Finset.disjoint_left]
    intro y hyT hyimg
    rcases Finset.mem_image.mp hyimg with ⟨x, hxT, rfl⟩
    have hx_ne_52 : x ≠ 52 := (Finset.mem_erase.mp hxT).1
    have hx_in_T : x ∈ T := hT_fin.mem_toFinset.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hxT).2).2
    have hy_in_T : f x ∈ T := hT_fin.mem_toFinset.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hyT).2).2
    have hne : x ≠ f x := by dsimp [f]; omega
    exact hnone x hx_in_T (f x) hy_in_T hne (by dsimp [f]; ring)
  have himg_card : (T'.image f).card = T'.card := by
    apply Finset.card_image_of_injective
    intro x y hxy
    dsimp [f] at hxy
    omega
  have hunion_sub : T' ∪ T'.image f ⊆ S' := Finset.union_subset hT'_sub_S' himg_sub_S'
  have hunion_card : (T' ∪ T'.image f).card ≤ S'.card := Finset.card_le_card hunion_sub
  rw [Finset.card_union_of_disjoint hdisj, himg_card] at hunion_card
  omega

end Thsis.Unit116
