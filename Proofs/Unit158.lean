import Statements.PutnamBench.Putnam1990B3

open Filter Topology Nat
open PutnamBench

namespace Thsis.Unit158

private lemma nat_sqrt_sq_eq {n : ℕ} (hx : ∃ x : ℤ, (n : ℤ) = x ^ 2) :
    Nat.sqrt n * Nat.sqrt n = n := by
  rcases hx with ⟨x, hx⟩
  have h1 : x.natAbs * x.natAbs = n := by
    have h2 : (x.natAbs : ℤ) * (x.natAbs : ℤ) = (n : ℤ) := by
      rw [← sq, Int.natAbs_sq, ← hx]
    exact_mod_cast h2
  have h_sqrt : Nat.sqrt n = x.natAbs := by
    rw [← h1, ← sq, Nat.sqrt_eq']
  rw [h_sqrt, h1]

private lemma nat_sqrt_lt_15 {n : ℕ} (hn : n ≤ 200) : Nat.sqrt n < 15 :=
  Nat.sqrt_lt'.mpr (by omega)

private def toFin15Tuple (A : Matrix (Fin 2) (Fin 2) ℕ) : (Fin 15 × Fin 15) × (Fin 15 × Fin 15) :=
  ((⟨Nat.sqrt (A 0 0) % 15, Nat.mod_lt _ (by norm_num)⟩,
    ⟨Nat.sqrt (A 0 1) % 15, Nat.mod_lt _ (by norm_num)⟩),
   (⟨Nat.sqrt (A 1 0) % 15, Nat.mod_lt _ (by norm_num)⟩,
    ⟨Nat.sqrt (A 1 1) % 15, Nat.mod_lt _ (by norm_num)⟩))

/-- Unit 158: PutnamBench.putnam_1990_b3 (Putnam 1990 B3). Prove exactly this statement; do not change it. -/
theorem proof (S : Set (Matrix (Fin 2) (Fin 2) ℕ))
(hS : ∀ A ∈ S, ∀ i j : Fin 2, (∃ x : ℤ, A i j = x ^ 2) ∧ A i j ≤ 200)
: (S.encard > 50387) → (∃ A ∈ S, ∃ B ∈ S, A ≠ B ∧ A * B = B * A) := by
  intro hcard
  have h_inj_on : Set.InjOn toFin15Tuple S := by
    intro A hA B hB hAB
    have h_entry : ∀ i j : Fin 2,
        Nat.sqrt (A i j) % 15 = Nat.sqrt (B i j) % 15 → A i j = B i j := by
      intro i j hij
      have hAij := hS A hA i j
      have hBij := hS B hB i j
      have hltA : Nat.sqrt (A i j) < 15 := nat_sqrt_lt_15 hAij.2
      have hltB : Nat.sqrt (B i j) < 15 := nat_sqrt_lt_15 hBij.2
      rw [Nat.mod_eq_of_lt hltA, Nat.mod_eq_of_lt hltB] at hij
      rw [← nat_sqrt_sq_eq hAij.1, ← nat_sqrt_sq_eq hBij.1, hij]
    ext i j
    fin_cases i <;> fin_cases j
    · exact h_entry 0 0 (congr_arg (fun p => p.1.1.val) hAB)
    · exact h_entry 0 1 (congr_arg (fun p => p.1.2.val) hAB)
    · exact h_entry 1 0 (congr_arg (fun p => p.2.1.val) hAB)
    · exact h_entry 1 1 (congr_arg (fun p => p.2.2.val) hAB)
  have h_img_fin : (toFin15Tuple '' S).Finite := Set.toFinite _
  let S_tup : Finset ((Fin 15 × Fin 15) × (Fin 15 × Fin 15)) := h_img_fin.toFinset
  have hS_tup_card : S_tup.card > 50387 := by
    have h_enc : (toFin15Tuple '' S).encard = S.encard := h_inj_on.encard_image
    rw [← h_enc, h_img_fin.encard_eq_coe_toFinset_card] at hcard
    exact_mod_cast hcard
  let D_tup : Finset ((Fin 15 × Fin 15) × (Fin 15 × Fin 15)) :=
    Finset.univ.image (fun p : Fin 15 × Fin 15 => ((p.1, 0), (0, p.2)))
  let E_tup : Finset ((Fin 15 × Fin 15) × (Fin 15 × Fin 15)) :=
    Finset.univ.image (fun a : Fin 15 => ((a, 1), (1, a)))
  have hD_card : D_tup.card = 225 := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro p q hpq
      ext <;> simp_all
  have hE_card : E_tup.card = 15 := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro a b hab
      simp_all
  have hDE_disj : Disjoint D_tup E_tup := by
    rw [Finset.disjoint_left]
    intro x hxD hxE
    rcases Finset.mem_image.mp hxD with ⟨⟨a, d⟩, _, rfl⟩
    rcases Finset.mem_image.mp hxE with ⟨b, _, hb⟩
    have h01 := congr_arg (fun p : (Fin 15 × Fin 15) × (Fin 15 × Fin 15) => p.1.2) hb
    simp at h01
  have hD_comm : ∀ A ∈ S, ∀ B ∈ S,
      toFin15Tuple A ∈ D_tup → toFin15Tuple B ∈ D_tup → A * B = B * A := by
    intro A hA B hB hAD hBD
    rcases Finset.mem_image.mp hAD with ⟨⟨a₁, d₁⟩, _, hAeq⟩
    rcases Finset.mem_image.mp hBD with ⟨⟨a₂, d₂⟩, _, hBeq⟩
    have hA01 : A 0 1 = 0 := by
      have h1 : (toFin15Tuple A).1.2 = 0 := by rw [← hAeq]
      have h2 : Nat.sqrt (A 0 1) % 15 = 0 := congr_arg Fin.val h1
      rw [Nat.mod_eq_of_lt (nat_sqrt_lt_15 (hS A hA 0 1).2)] at h2
      rw [← nat_sqrt_sq_eq (hS A hA 0 1).1, h2]
    have hA10 : A 1 0 = 0 := by
      have h1 : (toFin15Tuple A).2.1 = 0 := by rw [← hAeq]
      have h2 : Nat.sqrt (A 1 0) % 15 = 0 := congr_arg Fin.val h1
      rw [Nat.mod_eq_of_lt (nat_sqrt_lt_15 (hS A hA 1 0).2)] at h2
      rw [← nat_sqrt_sq_eq (hS A hA 1 0).1, h2]
    have hB01 : B 0 1 = 0 := by
      have h1 : (toFin15Tuple B).1.2 = 0 := by rw [← hBeq]
      have h2 : Nat.sqrt (B 0 1) % 15 = 0 := congr_arg Fin.val h1
      rw [Nat.mod_eq_of_lt (nat_sqrt_lt_15 (hS B hB 0 1).2)] at h2
      rw [← nat_sqrt_sq_eq (hS B hB 0 1).1, h2]
    have hB10 : B 1 0 = 0 := by
      have h1 : (toFin15Tuple B).2.1 = 0 := by rw [← hBeq]
      have h2 : Nat.sqrt (B 1 0) % 15 = 0 := congr_arg Fin.val h1
      rw [Nat.mod_eq_of_lt (nat_sqrt_lt_15 (hS B hB 1 0).2)] at h2
      rw [← nat_sqrt_sq_eq (hS B hB 1 0).1, h2]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hA01, hA10, hB01, hB10] <;> ring
  have hE_comm : ∀ A ∈ S, ∀ B ∈ S,
      toFin15Tuple A ∈ E_tup → toFin15Tuple B ∈ E_tup → A * B = B * A := by
    intro A hA B hB hAE hBE
    rcases Finset.mem_image.mp hAE with ⟨a₁, _, hAeq⟩
    rcases Finset.mem_image.mp hBE with ⟨a₂, _, hBeq⟩
    have hA_diag : A 0 0 = A 1 1 := by
      have h00 : (toFin15Tuple A).1.1 = a₁ := by rw [← hAeq]
      have h11 : (toFin15Tuple A).2.2 = a₁ := by rw [← hAeq]
      have h_eq : Nat.sqrt (A 0 0) % 15 = Nat.sqrt (A 1 1) % 15 := congr_arg Fin.val (h00.trans h11.symm)
      rw [Nat.mod_eq_of_lt (nat_sqrt_lt_15 (hS A hA 0 0).2),
          Nat.mod_eq_of_lt (nat_sqrt_lt_15 (hS A hA 1 1).2)] at h_eq
      rw [← nat_sqrt_sq_eq (hS A hA 0 0).1, ← nat_sqrt_sq_eq (hS A hA 1 1).1, h_eq]
    have hA01 : A 0 1 = 1 := by
      have h1 : (toFin15Tuple A).1.2 = 1 := by rw [← hAeq]
      have h2 : Nat.sqrt (A 0 1) % 15 = 1 := congr_arg Fin.val h1
      rw [Nat.mod_eq_of_lt (nat_sqrt_lt_15 (hS A hA 0 1).2)] at h2
      rw [← nat_sqrt_sq_eq (hS A hA 0 1).1, h2]
    have hA10 : A 1 0 = 1 := by
      have h1 : (toFin15Tuple A).2.1 = 1 := by rw [← hAeq]
      have h2 : Nat.sqrt (A 1 0) % 15 = 1 := congr_arg Fin.val h1
      rw [Nat.mod_eq_of_lt (nat_sqrt_lt_15 (hS A hA 1 0).2)] at h2
      rw [← nat_sqrt_sq_eq (hS A hA 1 0).1, h2]
    have hB_diag : B 0 0 = B 1 1 := by
      have h00 : (toFin15Tuple B).1.1 = a₂ := by rw [← hBeq]
      have h11 : (toFin15Tuple B).2.2 = a₂ := by rw [← hBeq]
      have h_eq : Nat.sqrt (B 0 0) % 15 = Nat.sqrt (B 1 1) % 15 := congr_arg Fin.val (h00.trans h11.symm)
      rw [Nat.mod_eq_of_lt (nat_sqrt_lt_15 (hS B hB 0 0).2),
          Nat.mod_eq_of_lt (nat_sqrt_lt_15 (hS B hB 1 1).2)] at h_eq
      rw [← nat_sqrt_sq_eq (hS B hB 0 0).1, ← nat_sqrt_sq_eq (hS B hB 1 1).1, h_eq]
    have hB01 : B 0 1 = 1 := by
      have h1 : (toFin15Tuple B).1.2 = 1 := by rw [← hBeq]
      have h2 : Nat.sqrt (B 0 1) % 15 = 1 := congr_arg Fin.val h1
      rw [Nat.mod_eq_of_lt (nat_sqrt_lt_15 (hS B hB 0 1).2)] at h2
      rw [← nat_sqrt_sq_eq (hS B hB 0 1).1, h2]
    have hB10 : B 1 0 = 1 := by
      have h1 : (toFin15Tuple B).2.1 = 1 := by rw [← hBeq]
      have h2 : Nat.sqrt (B 1 0) % 15 = 1 := congr_arg Fin.val h1
      rw [Nat.mod_eq_of_lt (nat_sqrt_lt_15 (hS B hB 1 0).2)] at h2
      rw [← nat_sqrt_sq_eq (hS B hB 1 0).1, h2]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, hA_diag, hA01, hA10, hB_diag, hB01, hB10] <;> ring
  by_contra h_none
  push Not at h_none
  have hSD_le : (S_tup ∩ D_tup).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro x hx y hy
    rw [Finset.mem_inter, h_img_fin.mem_toFinset] at hx hy
    rcases hx.1 with ⟨A, hA, rfl⟩
    rcases hy.1 with ⟨B, hB, rfl⟩
    by_contra hne
    have hAB : A ≠ B := fun h => hne (congr_arg toFin15Tuple h)
    exact h_none A hA B hB hAB (hD_comm A hA B hB hx.2 hy.2)
  have hSE_le : (S_tup ∩ E_tup).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro x hx y hy
    rw [Finset.mem_inter, h_img_fin.mem_toFinset] at hx hy
    rcases hx.1 with ⟨A, hA, rfl⟩
    rcases hy.1 with ⟨B, hB, rfl⟩
    by_contra hne
    have hAB : A ≠ B := fun h => hne (congr_arg toFin15Tuple h)
    exact h_none A hA B hB hAB (hE_comm A hA B hB hx.2 hy.2)
  have hDE_card : (D_tup ∪ E_tup).card = 240 := by
    rw [Finset.card_union_of_disjoint hDE_disj, hD_card, hE_card]
  have h_compl_card : (D_tup ∪ E_tup)ᶜ.card = 50385 := by
    have h1 := Finset.card_compl (D_tup ∪ E_tup)
    have h2 : Fintype.card ((Fin 15 × Fin 15) × (Fin 15 × Fin 15)) = 50625 := by simp
    omega
  have h_Sdiff_sub : S_tup \ (D_tup ∪ E_tup) ⊆ (D_tup ∪ E_tup)ᶜ := by
    intro x hx
    rw [Finset.mem_sdiff] at hx
    rw [Finset.mem_compl]
    exact hx.2
  have h_Sdiff_le : (S_tup \ (D_tup ∪ E_tup)).card ≤ 50385 := by
    rw [← h_compl_card]
    exact Finset.card_le_card h_Sdiff_sub
  have h_S_decomp : S_tup.card ≤ (S_tup \ (D_tup ∪ E_tup)).card + (S_tup ∩ D_tup).card + (S_tup ∩ E_tup).card := by
    have h1 : S_tup.card = (S_tup \ (D_tup ∪ E_tup)).card + (S_tup ∩ (D_tup ∪ E_tup)).card :=
      (Finset.card_sdiff_add_card_inter S_tup (D_tup ∪ E_tup)).symm
    have h2 : S_tup ∩ (D_tup ∪ E_tup) = (S_tup ∩ D_tup) ∪ (S_tup ∩ E_tup) := Finset.inter_union_distrib_left _ _ _
    have h3 : ((S_tup ∩ D_tup) ∪ (S_tup ∩ E_tup)).card ≤ (S_tup ∩ D_tup).card + (S_tup ∩ E_tup).card :=
      Finset.card_union_le _ _
    rw [← h2] at h3
    omega
  omega

end Thsis.Unit158
