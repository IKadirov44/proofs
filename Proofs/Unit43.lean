import Statements.PutnamBench.Putnam1966B5

open Topology Filter
open PutnamBench

namespace Thsis.Unit43

/-- Unit 43: PutnamBench.putnam_1966_b5 (Putnam 1966 B5). Prove exactly this statement; do not change it. -/
theorem proof (S : Finset (EuclideanSpace ℝ (Fin 2)))
(hcard : S.card ≥ 3)
(hS : ∀ s ⊆ S, s.card = 3 → ¬Collinear ℝ (s : Set (EuclideanSpace ℝ (Fin 2))))
: ∃ L : ZMod S.card → (EuclideanSpace ℝ (Fin 2)), (∀ p ∈ S, ∃! i : ZMod S.card, p = L i) ∧
∀ i j : ZMod S.card, i ≠ j → (∀ I : EuclideanSpace ℝ (Fin 2),
(I ∈ segment ℝ (L i) (L (i + 1)) ∧ I ∈ segment ℝ (L j) (L (j + 1))) →
I = L i ∨ I = L (i + 1) ∨ I = L j ∨ I = L (j + 1)) := by
  haveI : NeZero S.card := ⟨by omega⟩
  haveI : Fact (1 < S.card) := ⟨by omega⟩
  have h_bad_fin : {t : ℝ | ∃ P ∈ S, ∃ Q ∈ S, P ≠ Q ∧ inner ℝ (P - Q) !₂[1, t] = 0}.Finite := by
    have hsub : {t : ℝ | ∃ P ∈ S, ∃ Q ∈ S, P ≠ Q ∧ inner ℝ (P - Q) !₂[1, t] = 0} ⊆
        (S.product S).biUnion (fun pq =>
          if pq.1 1 = pq.2 1 then ∅ else {-(pq.1 0 - pq.2 0) / (pq.1 1 - pq.2 1)}) := by
      intro t ⟨P, hP, Q, hQ, hPQ, hzero⟩
      rw [Finset.mem_coe, Finset.mem_biUnion]
      refine ⟨(P, Q), Finset.mem_product.mpr ⟨hP, hQ⟩, ?_⟩
      rw [PiLp.inner_apply, Fin.sum_univ_two] at hzero
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial,
        PiLp.sub_apply] at hzero
      by_cases h1 : P 1 = Q 1
      · rw [h1, sub_self, mul_zero, add_zero, one_mul] at hzero
        have h0 : P 0 = Q 0 := sub_eq_zero.mp hzero
        exfalso
        apply hPQ
        ext k
        fin_cases k <;> assumption
      · simp only [h1, ↓reduceIte, Finset.mem_singleton]
        have hne : P 1 - Q 1 ≠ 0 := sub_ne_zero.mpr h1
        field_simp [hne]
        linarith
    exact Finset.finite_toSet _ |>.subset hsub
  obtain ⟨t, ht⟩ := (Set.infinite_univ.sdiff h_bad_fin).nonempty
  simp only [Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_ofPred_eq, not_exists, not_and] at ht
  let w : EuclideanSpace ℝ (Fin 2) := !₂[1, t]
  have hw_ne : w ≠ 0 := by
    intro h
    have : w 0 = 0 := by rw [h]; rfl
    simp [w] at this
  let v := (‖w‖)⁻¹ • w
  have hv_norm : ‖v‖ = 1 := by
    simp only [v, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw_ne)
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨P₀, hP₀, hP₀_min⟩ := S.exists_min_image (fun P => inner ℝ P v) hS_ne
  have hv_pos : ∀ P ∈ S.erase P₀, 0 < inner ℝ (P - P₀) v := by
    intro P hP
    have hPS := Finset.mem_of_mem_erase hP
    have hne := Finset.ne_of_mem_erase hP
    have hle := hP₀_min P hPS
    have hne_inner : inner ℝ (P - P₀) v ≠ 0 := by
      intro h0
      apply ht P hPS P₀ hP₀ hne
      simp only [v, real_inner_smul_right, mul_eq_zero, inv_eq_zero, norm_eq_zero, hw_ne] at h0
      simpa [w] using h0
    rw [inner_sub_left] at hne_inner ⊢
    exact lt_of_le_of_ne (sub_nonneg.mpr hle) hne_inner.symm
  let vperp : EuclideanSpace ℝ (Fin 2) := !₂[-(v 1), v 0]
  let slope : EuclideanSpace ℝ (Fin 2) → ℝ := fun P => inner ℝ (P - P₀) vperp / inner ℝ (P - P₀) v
  let Llist := (S.erase P₀).toList.mergeSort (fun x y => decide (slope x ≤ slope y))
  have hL_len : Llist.length = S.card - 1 := by
    rw [List.length_mergeSort, Finset.length_toList, Finset.card_erase_of_mem hP₀]
  have hL_sorted : Llist.Pairwise (fun x y => slope x ≤ slope y) := by
    have hpw := List.pairwise_mergeSort (le := fun x y => decide (slope x ≤ slope y))
      (fun a b c h₁ h₂ => decide_eq_true ((of_decide_eq_true h₁).trans (of_decide_eq_true h₂)))
      (fun a b => by rcases le_total (slope a) (slope b) with h | h <;> simp [h])
      (S.erase P₀).toList
    exact hpw.imp (fun h => of_decide_eq_true h)
  have hL_nodup : Llist.Nodup :=
    (List.mergeSort_perm (S.erase P₀).toList _).nodup_iff.mpr (Finset.nodup_toList _)
  have hL_mem : ∀ x, x ∈ Llist ↔ x ∈ S.erase P₀ := fun x =>
    (List.mem_mergeSort).trans Finset.mem_toList
  let P : Fin (S.card - 1) → EuclideanSpace ℝ (Fin 2) := fun i => Llist[i.1]'(by omega)
  have hP_mem : ∀ i : Fin (S.card - 1), P i ∈ S.erase P₀ := fun i =>
    (hL_mem (P i)).mp (List.getElem_mem _)
  have hP_inj : Function.Injective P := by
    intro i j hij
    have hval : i.1 = j.1 := (List.Nodup.getElem_inj_iff hL_nodup).mp hij
    exact Fin.ext hval
  have hP_surj : ∀ Q ∈ S.erase P₀, ∃ i : Fin (S.card - 1), P i = Q := by
    intro Q hQ
    obtain ⟨k, hk, hLk⟩ := List.mem_iff_getElem.mp ((hL_mem Q).mpr hQ)
    exact ⟨⟨k, by omega⟩, hLk⟩
  have h_orthonorm : ∀ x : EuclideanSpace ℝ (Fin 2),
      ‖x‖ ^ 2 = inner ℝ x v ^ 2 + inner ℝ x vperp ^ 2 := by
    intro x
    have hv_sq : v 0 ^ 2 + v 1 ^ 2 = 1 := by
      have h := congr_arg (· ^ 2) hv_norm
      rw [EuclideanSpace.norm_sq_eq] at h
      simpa [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using h
    rw [EuclideanSpace.norm_sq_eq]
    simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial, vperp,
      Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    nlinarith [hv_sq]
  have hP_slope_lt : ∀ i j : Fin (S.card - 1), i < j → slope (P i) < slope (P j) := by
    intro i j hij
    have hle : slope (P i) ≤ slope (P j) :=
      List.pairwise_iff_getElem.mp hL_sorted i.1 j.1 (by omega) (by omega) hij
    refine lt_of_le_of_ne hle ?_
    intro heq
    have hPi := hP_mem i
    have hPj := hP_mem j
    have hne_ij : P i ≠ P j := fun h => absurd (hP_inj h) (ne_of_lt hij)
    set xi := inner ℝ (P i - P₀) v
    set xj := inner ℝ (P j - P₀) v
    have hxi : 0 < xi := hv_pos (P i) hPi
    have hxj : 0 < xj := hv_pos (P j) hPj
    have h_perp : inner ℝ (P i - P₀) vperp * xj = inner ℝ (P j - P₀) vperp * xi := by
      have this := heq
      dsimp only [slope] at this
      change inner ℝ (P i - P₀) vperp / xi = inner ℝ (P j - P₀) vperp / xj at this
      field_simp [hxi.ne', hxj.ne'] at this
      linarith [this]
    have h_vec : xj • (P i - P₀) = xi • (P j - P₀) := by
      have h1 : inner ℝ (xj • (P i - P₀)) v = inner ℝ (xi • (P j - P₀)) v := by
        simp [real_inner_smul_left]; ring
      have h2 : inner ℝ (xj • (P i - P₀)) vperp = inner ℝ (xi • (P j - P₀)) vperp := by
        simp [real_inner_smul_left]; linarith [h_perp]
      rw [← sub_eq_zero]
      have hsq := h_orthonorm (xj • (P i - P₀) - xi • (P j - P₀))
      rw [inner_sub_left, inner_sub_left, h1, h2, sub_self, sub_self] at hsq
      norm_num at hsq
      exact hsq
    have h_col : Collinear ℝ ({P₀, P i, P j} : Set (EuclideanSpace ℝ (Fin 2))) := by
      rw [collinear_iff_exists_forall_eq_smul_vadd]
      refine ⟨P₀, P j - P₀, fun p hp => ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl
      · exact ⟨0, by simp⟩
      · refine ⟨xi / xj, ?_⟩
        have h1 : P i - P₀ = (xi / xj) • (P j - P₀) := by
          rw [← smul_right_inj hxj.ne', smul_smul, mul_div_cancel₀ _ hxj.ne']
          exact h_vec
        rw [vadd_eq_add, ← h1]; abel
      · exact ⟨1, by simp [vadd_eq_add]⟩
    have hsub : ({P₀, P i, P j} : Finset (EuclideanSpace ℝ (Fin 2))) ⊆ S := by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · exact hP₀
      · exact Finset.mem_of_mem_erase hPi
      · exact Finset.mem_of_mem_erase hPj
    have hcard3 : ({P₀, P i, P j} : Finset (EuclideanSpace ℝ (Fin 2))).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hne_ij]
      · simp [(Finset.ne_of_mem_erase hPi).symm, (Finset.ne_of_mem_erase hPj).symm]
    exact hS _ hsub hcard3 (by simpa using h_col)
  let L : ZMod S.card → EuclideanSpace ℝ (Fin 2) := fun i =>
    if h0 : i.val = 0 then P₀ else P ⟨i.val - 1, by have := ZMod.val_lt i; omega⟩
  have hL_inj : Function.Injective L := by
    intro i j hij
    dsimp only [L] at hij
    by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
    · exact ZMod.val_injective S.card (hi.trans hj.symm)
    · rw [dif_pos hi, dif_neg hj] at hij
      exfalso
      exact (Finset.ne_of_mem_erase (hP_mem _)).symm hij
    · rw [dif_neg hi, dif_pos hj] at hij
      exfalso
      exact Finset.ne_of_mem_erase (hP_mem _) hij
    · rw [dif_neg hi, dif_neg hj] at hij
      have h_eq := congr_arg Fin.val (hP_inj hij)
      dsimp only at h_eq
      exact ZMod.val_injective S.card (by omega)
  have hL_mem : ∀ i : ZMod S.card, L i ∈ S := by
    intro i
    dsimp only [L]
    split_ifs
    · exact hP₀
    · exact Finset.mem_of_mem_erase (hP_mem _)
  refine ⟨L, ?_, ?_⟩
  · intro p hp
    by_cases hp0 : p = P₀
    · subst hp0
      refine ⟨0, ?_, ?_⟩
      · simp [L]
      · intro j hj
        exact hL_inj (by rw [← hj]; simp [L])
    · obtain ⟨k, hk⟩ := hP_surj p (Finset.mem_erase.mpr ⟨hp0, hp⟩)
      have hk1 : (k.1 + 1 : ℕ) < S.card := by omega
      let i : ZMod S.card := ((k.1 + 1 : ℕ) : ZMod S.card)
      have hi_val : i.val = k.1 + 1 := ZMod.val_natCast_of_lt hk1
      have hi0 : i.val ≠ 0 := by omega
      have hLi : L i = p := by
        dsimp only [L]
        rw [dif_neg hi0]
        convert hk using 2
        ext
        simp [hi_val]
      refine ⟨i, hLi.symm, fun j hj => ?_⟩
      exact hL_inj (hj.symm.trans hLi.symm)
  · intro i j hij I ⟨hIi, hIj⟩
    have h_seg_slope : ∀ {A B : EuclideanSpace ℝ (Fin 2)},
        0 < inner ℝ (A - P₀) v → 0 < inner ℝ (B - P₀) v → slope A < slope B →
        ∀ {I : EuclideanSpace ℝ (Fin 2)}, I ∈ segment ℝ A B →
        0 < inner ℝ (I - P₀) v ∧ slope A ≤ slope I ∧ slope I ≤ slope B ∧
        (slope I = slope A ↔ I = A) ∧ (slope I = slope B ↔ I = B) := by
      intro A B hxA hxB hsl I hI
      rw [segment_eq_image] at hI
      obtain ⟨s, hs, rfl⟩ := hI
      rcases hs with ⟨hs0, hs1⟩
      have hI_sub : ((1 - s) • A + s • B) - P₀ = (1 - s) • (A - P₀) + s • (B - P₀) := by module
      have hxI : 0 < inner ℝ (((1 - s) • A + s • B) - P₀) v := by
        rw [hI_sub, inner_add_left, real_inner_smul_left, real_inner_smul_left]
        rcases eq_or_lt_of_le hs0 with rfl | hs0'
        · linarith
        · nlinarith [sub_nonneg.mpr hs1]
      have hdet : 0 < inner ℝ (A - P₀) v * inner ℝ (B - P₀) vperp -
          inner ℝ (A - P₀) vperp * inner ℝ (B - P₀) v := by
        dsimp only [slope] at hsl
        rw [div_lt_div_iff₀ hxA hxB] at hsl
        linarith
      have hdiffA : slope ((1 - s) • A + s • B) - slope A =
          s * (inner ℝ (A - P₀) v * inner ℝ (B - P₀) vperp -
            inner ℝ (A - P₀) vperp * inner ℝ (B - P₀) v) /
            (inner ℝ (((1 - s) • A + s • B) - P₀) v * inner ℝ (A - P₀) v) := by
        dsimp only [slope]
        rw [hI_sub, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
          real_inner_smul_left, real_inner_smul_left]
        have hxI' : (1 - s) * inner ℝ (A - P₀) v + s * inner ℝ (B - P₀) v ≠ 0 := by
          rw [hI_sub, inner_add_left, real_inner_smul_left, real_inner_smul_left] at hxI
          exact hxI.ne'
        field_simp [hxI', hxA.ne']
        ring
      have hdiffB : slope B - slope ((1 - s) • A + s • B) =
          (1 - s) * (inner ℝ (A - P₀) v * inner ℝ (B - P₀) vperp -
            inner ℝ (A - P₀) vperp * inner ℝ (B - P₀) v) /
            (inner ℝ (B - P₀) v * inner ℝ (((1 - s) • A + s • B) - P₀) v) := by
        dsimp only [slope]
        have hxI_eq : inner ℝ (((1 - s) • A + s • B) - P₀) v =
            (1 - s) * inner ℝ (A - P₀) v + s * inner ℝ (B - P₀) v := by
          rw [hI_sub, inner_add_left, real_inner_smul_left, real_inner_smul_left]
        have hyI_eq : inner ℝ (((1 - s) • A + s • B) - P₀) vperp =
            (1 - s) * inner ℝ (A - P₀) vperp + s * inner ℝ (B - P₀) vperp := by
          rw [hI_sub, inner_add_left, real_inner_smul_left, real_inner_smul_left]
        field_simp [hxI.ne', hxB.ne']
        rw [hxI_eq, hyI_eq]
        ring
      have hleA : slope A ≤ slope ((1 - s) • A + s • B) := by
        rw [← sub_nonneg, hdiffA]
        exact div_nonneg (mul_nonneg hs0 hdet.le) (mul_nonneg hxI.le hxA.le)
      have hleB : slope ((1 - s) • A + s • B) ≤ slope B := by
        rw [← sub_nonneg, hdiffB]
        exact div_nonneg (mul_nonneg (sub_nonneg.mpr hs1) hdet.le) (mul_nonneg hxB.le hxI.le)
      have hAB_ne : A ≠ B := by
        intro hAB; subst hAB; exact lt_irrefl _ hsl
      refine ⟨hxI, hleA, hleB, ?_, ?_⟩
      · constructor
        · intro heq
          have h0 : s * (inner ℝ (A - P₀) v * inner ℝ (B - P₀) vperp -
              inner ℝ (A - P₀) vperp * inner ℝ (B - P₀) v) = 0 := by
            have := sub_eq_zero.mpr heq
            rw [hdiffA] at this
            exact (div_eq_zero_iff.mp this).resolve_right (mul_pos hxI hxA).ne'
          rcases mul_eq_zero.mp h0 with rfl | h0
          · simp
          · linarith
        · intro heq; rw [heq]
      · constructor
        · intro heq
          have h0 : (1 - s) * (inner ℝ (A - P₀) v * inner ℝ (B - P₀) vperp -
              inner ℝ (A - P₀) vperp * inner ℝ (B - P₀) v) = 0 := by
            have := sub_eq_zero.mpr heq.symm
            rw [hdiffB] at this
            exact (div_eq_zero_iff.mp this).resolve_right (mul_pos hxB hxI).ne'
          rcases mul_eq_zero.mp h0 with h1s | h0
          · have : s = 1 := by linarith
            subst this; simp
          · linarith
        · intro heq; rw [heq]
    have h_seg_P0 : ∀ {A : EuclideanSpace ℝ (Fin 2)},
        0 < inner ℝ (A - P₀) v → ∀ {I : EuclideanSpace ℝ (Fin 2)},
        I ∈ segment ℝ P₀ A → I = P₀ ∨ (0 < inner ℝ (I - P₀) v ∧ slope I = slope A) := by
      intro A hxA I hI
      rw [segment_eq_image] at hI
      obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := hI
      rcases eq_or_lt_of_le hs0 with rfl | hs0'
      · left; simp
      · right
        have hI_sub : ((1 - s) • P₀ + s • A) - P₀ = s • (A - P₀) := by module
        have hxI : 0 < inner ℝ (((1 - s) • P₀ + s • A) - P₀) v := by
          rw [hI_sub, real_inner_smul_left]
          exact mul_pos hs0' hxA
        refine ⟨hxI, ?_⟩
        dsimp only [slope]
        rw [hI_sub, real_inner_smul_left, real_inner_smul_left]
        field_simp [hs0'.ne', hxA.ne']
    have h_seg_to_P0 : ∀ {A : EuclideanSpace ℝ (Fin 2)},
        0 < inner ℝ (A - P₀) v → ∀ {I : EuclideanSpace ℝ (Fin 2)},
        I ∈ segment ℝ A P₀ → I = P₀ ∨ (0 < inner ℝ (I - P₀) v ∧ slope I = slope A) := by
      intro A hxA I hI
      rw [segment_symm] at hI
      exact h_seg_P0 hxA hI
    have h_val_succ : ∀ k : ZMod S.card, (k + 1).val = if k.val + 1 = S.card then 0 else k.val + 1 := by
      intro k
      have hk := ZMod.val_lt k
      by_cases h : k.val + 1 = S.card
      · rw [if_pos h]
        have : k + 1 = ((S.card : ℕ) : ZMod S.card) := by
          apply ZMod.val_injective S.card
          rw [ZMod.val_add, ZMod.val_one, h, ZMod.natCast_self, ZMod.val_zero]
          simp
        rw [this, ZMod.natCast_self, ZMod.val_zero]
      · rw [if_neg h]
        rw [ZMod.val_add, ZMod.val_one, Nat.mod_eq_of_lt (by omega)]
    -- Helper to describe any segment [L k, L (k + 1)]:
    have h_arc : ∀ k : ZMod S.card,
        (k.val = 0 ∧ L k = P₀ ∧ L (k + 1) = P ⟨0, by omega⟩) ∨
        (k.val + 1 = S.card ∧ L k = P ⟨S.card - 2, by omega⟩ ∧ L (k + 1) = P₀) ∨
        (∃ h1 : 0 < k.val, ∃ h2 : k.val + 1 < S.card,
          L k = P ⟨k.val - 1, by omega⟩ ∧ L (k + 1) = P ⟨k.val, by omega⟩) := by
      intro k
      have hk := ZMod.val_lt k
      by_cases h0 : k.val = 0
      · left
        refine ⟨h0, ?_, ?_⟩
        · dsimp only [L]; rw [dif_pos h0]
        · have hs := h_val_succ k
          rw [h0, if_neg (by omega)] at hs
          dsimp only [L]; rw [dif_neg (by omega)]
          congr 1; ext; dsimp; omega
      · by_cases hlast : k.val + 1 = S.card
        · right; left
          refine ⟨hlast, ?_, ?_⟩
          · dsimp only [L]; rw [dif_neg h0]
            congr 1; ext; dsimp; omega
          · have hs := h_val_succ k
            rw [if_pos hlast] at hs
            dsimp only [L]; rw [dif_pos hs]
        · right; right
          refine ⟨by omega, by omega, ?_, ?_⟩
          · dsimp only [L]; rw [dif_neg h0]
          · have hs := h_val_succ k
            rw [if_neg hlast] at hs
            dsimp only [L]; rw [dif_neg (by omega)]
            congr 1; ext; dsimp; omega
    -- Now analyze the 3x3 cases for i and j!
    rcases h_arc i with ⟨hi0, hLi, hLi1⟩ | ⟨hilast, hLi, hLi1⟩ | ⟨hi_pos, hi_lt, hLi, hLi1⟩ <;>
    rcases h_arc j with ⟨hj0, hLj, hLj1⟩ | ⟨hjlast, hLj, hLj1⟩ | ⟨hj_pos, hj_lt, hLj, hLj1⟩
    · exact absurd (ZMod.val_injective S.card (hi0.trans hj0.symm)) hij
    · rw [hLi, hLi1] at hIi; rw [hLj, hLj1] at hIj
      rcases h_seg_P0 (hv_pos _ (hP_mem _)) hIi with rfl | ⟨_, hsl1⟩
      · left; exact hLi.symm
      rcases h_seg_to_P0 (hv_pos _ (hP_mem _)) hIj with rfl | ⟨_, hsl2⟩
      · left; exact hLi.symm
      exfalso
      have := hP_slope_lt ⟨0, by omega⟩ ⟨S.card - 2, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
      linarith
    · rw [hLi, hLi1] at hIi; rw [hLj, hLj1] at hIj
      rcases h_seg_P0 (hv_pos _ (hP_mem _)) hIi with rfl | ⟨_, hsl1⟩
      · left; exact hLi.symm
      have hsl := h_seg_slope (hv_pos _ (hP_mem ⟨j.val - 1, by omega⟩))
        (hv_pos _ (hP_mem ⟨j.val, by omega⟩))
        (hP_slope_lt ⟨j.val - 1, by omega⟩ ⟨j.val, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))) hIj
      by_cases hj1 : j.val = 1
      · have h_eq : slope I = slope (P ⟨j.val - 1, by omega⟩) := by
          have : (⟨0, by omega⟩ : Fin (S.card - 1)) = ⟨j.val - 1, by omega⟩ := by ext; dsimp; omega
          rw [hsl1, this]
        right; right; left
        rw [hLj]
        exact hsl.2.2.2.1.mp h_eq
      · exfalso
        have h_lt := hP_slope_lt ⟨0, by omega⟩ ⟨j.val - 1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
        linarith [hsl.2.1]
    · rw [hLi, hLi1] at hIi; rw [hLj, hLj1] at hIj
      rcases h_seg_to_P0 (hv_pos _ (hP_mem _)) hIi with rfl | ⟨_, hsl1⟩
      · right; left; exact hLi1.symm
      rcases h_seg_P0 (hv_pos _ (hP_mem _)) hIj with rfl | ⟨_, hsl2⟩
      · right; left; exact hLi1.symm
      exfalso
      have := hP_slope_lt ⟨0, by omega⟩ ⟨S.card - 2, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
      linarith
    · exact absurd (ZMod.val_injective S.card (by omega)) hij
    · rw [hLi, hLi1] at hIi; rw [hLj, hLj1] at hIj
      rcases h_seg_to_P0 (hv_pos _ (hP_mem _)) hIi with rfl | ⟨_, hsl1⟩
      · right; left; exact hLi1.symm
      have hsl := h_seg_slope (hv_pos _ (hP_mem ⟨j.val - 1, by omega⟩))
        (hv_pos _ (hP_mem ⟨j.val, by omega⟩))
        (hP_slope_lt ⟨j.val - 1, by omega⟩ ⟨j.val, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))) hIj
      by_cases hjlast' : j.val + 2 = S.card
      · have h_eq : slope I = slope (P ⟨j.val, by omega⟩) := by
          have : (⟨S.card - 2, by omega⟩ : Fin (S.card - 1)) = ⟨j.val, by omega⟩ := by ext; dsimp; omega
          rw [hsl1, this]
        right; right; right
        rw [hLj1]
        exact hsl.2.2.2.2.mp h_eq
      · exfalso
        have h_lt := hP_slope_lt ⟨j.val, by omega⟩ ⟨S.card - 2, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
        linarith [hsl.2.2.1]
    · rw [hLi, hLi1] at hIi; rw [hLj, hLj1] at hIj
      rcases h_seg_P0 (hv_pos _ (hP_mem _)) hIj with rfl | ⟨_, hsl2⟩
      · right; right; left; exact hLj.symm
      have hsl := h_seg_slope (hv_pos _ (hP_mem ⟨i.val - 1, by omega⟩))
        (hv_pos _ (hP_mem ⟨i.val, by omega⟩))
        (hP_slope_lt ⟨i.val - 1, by omega⟩ ⟨i.val, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))) hIi
      by_cases hi1 : i.val = 1
      · have h_eq : slope I = slope (P ⟨i.val - 1, by omega⟩) := by
          have : (⟨0, by omega⟩ : Fin (S.card - 1)) = ⟨i.val - 1, by omega⟩ := by ext; dsimp; omega
          rw [hsl2, this]
        left; rw [hLi]; exact hsl.2.2.2.1.mp h_eq
      · exfalso
        have h_lt := hP_slope_lt ⟨0, by omega⟩ ⟨i.val - 1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
        linarith [hsl.2.1]
    · rw [hLi, hLi1] at hIi; rw [hLj, hLj1] at hIj
      rcases h_seg_to_P0 (hv_pos _ (hP_mem _)) hIj with rfl | ⟨_, hsl2⟩
      · right; right; right; exact hLj1.symm
      have hsl := h_seg_slope (hv_pos _ (hP_mem ⟨i.val - 1, by omega⟩))
        (hv_pos _ (hP_mem ⟨i.val, by omega⟩))
        (hP_slope_lt ⟨i.val - 1, by omega⟩ ⟨i.val, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))) hIi
      by_cases hilast' : i.val + 2 = S.card
      · have h_eq : slope I = slope (P ⟨i.val, by omega⟩) := by
          have : (⟨S.card - 2, by omega⟩ : Fin (S.card - 1)) = ⟨i.val, by omega⟩ := by ext; dsimp; omega
          rw [hsl2, this]
        right; left; rw [hLi1]; exact hsl.2.2.2.2.mp h_eq
      · exfalso
        have h_lt := hP_slope_lt ⟨i.val, by omega⟩ ⟨S.card - 2, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
        linarith [hsl.2.2.1]
    · rw [hLi, hLi1] at hIi; rw [hLj, hLj1] at hIj
      have hsli := h_seg_slope (hv_pos _ (hP_mem ⟨i.val - 1, by omega⟩))
        (hv_pos _ (hP_mem ⟨i.val, by omega⟩))
        (hP_slope_lt ⟨i.val - 1, by omega⟩ ⟨i.val, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))) hIi
      have hslj := h_seg_slope (hv_pos _ (hP_mem ⟨j.val - 1, by omega⟩))
        (hv_pos _ (hP_mem ⟨j.val, by omega⟩))
        (hP_slope_lt ⟨j.val - 1, by omega⟩ ⟨j.val, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))) hIj
      have hne_val : i.val ≠ j.val := fun h => hij (ZMod.val_injective S.card h)
      rcases lt_or_gt_of_ne hne_val with hlt | hgt
      · by_cases h_adj : i.val + 1 = j.val
        · have h_eq_pt : (⟨i.val, by omega⟩ : Fin (S.card - 1)) = ⟨j.val - 1, by omega⟩ := by ext; dsimp; omega
          have h_sl_eq : slope I = slope (P ⟨i.val, by omega⟩) := by
            have h1 := hsli.2.2.1
            have h2 := hslj.2.1
            rw [← h_eq_pt] at h2
            linarith
          right; left; rw [hLi1]; exact hsli.2.2.2.2.mp h_sl_eq
        · exfalso
          have h_lt := hP_slope_lt ⟨i.val, by omega⟩ ⟨j.val - 1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
          linarith [hsli.2.2.1, hslj.2.1]
      · by_cases h_adj : j.val + 1 = i.val
        · have h_eq_pt : (⟨j.val, by omega⟩ : Fin (S.card - 1)) = ⟨i.val - 1, by omega⟩ := by ext; dsimp; omega
          have h_sl_eq : slope I = slope (P ⟨j.val, by omega⟩) := by
            have h1 := hslj.2.2.1
            have h2 := hsli.2.1
            rw [← h_eq_pt] at h2
            linarith
          right; right; right; rw [hLj1]; exact hslj.2.2.2.2.mp h_sl_eq
        · exfalso
          have h_lt := hP_slope_lt ⟨j.val, by omega⟩ ⟨i.val - 1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
          linarith [hslj.2.2.1, hsli.2.1]

end Thsis.Unit43

