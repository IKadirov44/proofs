import Statements.PutnamBench.Putnam1967A2

open Nat Topology Filter
open PutnamBench

namespace Thsis.Unit46

/-- Unit 46: PutnamBench.putnam_1967_a2 (Putnam 1967 A2). Prove exactly this statement; do not change it. -/
private def Mset (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℕ) :=
  {A | (∀ i j, A i j = A j i) ∧ (∀ j, (∑ i, A i j) = 1)}

open Classical in
private noncomputable def Mfin (n : ℕ) : Finset (Matrix (Fin n) (Fin n) (Fin 2)) :=
  Finset.univ.filter (fun A => (∀ i j, A i j = A j i) ∧ (∀ j, (∑ i, (A i j : ℕ)) = 1))

private lemma mem_Mfin {n : ℕ} {A : Matrix (Fin n) (Fin n) (Fin 2)} :
    A ∈ Mfin n ↔ (∀ i j, A i j = A j i) ∧ (∀ j, (∑ i, (A i j : ℕ)) = 1) := by
  classical
  simp [Mfin]

private def removeFin {m : ℕ} (k i : Fin (m + 1)) (h : i ≠ k) : Fin m :=
  if hlt : i.1 < k.1 then ⟨i.1, by have := k.isLt; omega⟩
  else ⟨i.1 - 1, by have := i.isLt; have := Fin.val_ne_of_ne h; omega⟩

private lemma removeFin_succAbove {m : ℕ} (k : Fin (m + 1)) (x : Fin m) :
    removeFin k (k.succAbove x) (Fin.succAbove_ne k x) = x := by
  by_cases hx : x.castSucc < k
  · have h1 : k.succAbove x = x.castSucc := Fin.succAbove_of_castSucc_lt k x hx
    have h2 : (k.succAbove x).1 < k.1 := by rw [h1]; exact hx
    rw [removeFin, dif_pos h2]
    ext; simp [h1]
  · have h1 : k.succAbove x = x.succ := Fin.succAbove_of_le_castSucc k x (Fin.not_lt.mp hx)
    have hlt : k.1 ≤ x.1 := Fin.not_lt.mp hx
    have h2 : ¬ (k.succAbove x).1 < k.1 := by rw [h1]; simp; omega
    rw [removeFin, dif_neg h2]
    ext; simp [h1]

private lemma succAbove_removeFin {m : ℕ} (k i : Fin (m + 1)) (h : i ≠ k) :
    k.succAbove (removeFin k i h) = i := by
  by_cases hi : i.1 < k.1
  · have h1 : removeFin k i h = ⟨i.1, by have := k.isLt; omega⟩ := dif_pos hi
    rw [h1, Fin.succAbove_of_castSucc_lt _ _ hi]
    ext; rfl
  · have hne : i.1 ≠ k.1 := Fin.val_ne_of_ne h
    have h1 : removeFin k i h = ⟨i.1 - 1, by have := i.isLt; omega⟩ := dif_neg hi
    rw [h1, Fin.succAbove_of_le_castSucc _ _ (by change k.1 ≤ i.1 - 1; omega)]
    exact Fin.ext (by change (i.1 - 1) + 1 = i.1; omega)

private lemma Mset_ncard_eq (n : ℕ) : (Mset n).ncard = (Mfin n).card := by
  let f : Matrix (Fin n) (Fin n) (Fin 2) → Matrix (Fin n) (Fin n) ℕ :=
    fun A i j => (A i j : ℕ)
  have hf_inj : Function.Injective f := by
    intro A B h
    ext i j
    have := congr_fun (congr_fun h i) j
    exact this
  have himg : f '' (Mfin n : Set (Matrix (Fin n) (Fin n) (Fin 2))) = Mset n := by
    ext A
    simp only [Set.mem_image, Finset.mem_coe, Mfin, Finset.mem_filter, Finset.mem_univ,
      true_and, Mset, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨B, ⟨hB1, hB2⟩, rfl⟩
      exact ⟨fun i j => by simp [f, hB1 i j], fun j => by simpa [f] using hB2 j⟩
    · rintro ⟨hA1, hA2⟩
      have hle : ∀ i j, A i j < 2 := by
        intro i j
        have hsum : (∑ i', A i' j) = 1 := hA2 j
        have : A i j ≤ ∑ i', A i' j :=
          Finset.single_le_sum (f := fun i' => A i' j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        omega
      refine ⟨fun i j => ⟨A i j, hle i j⟩, ⟨fun i j => Fin.ext (hA1 i j), fun j => ?_⟩, ?_⟩
      · simpa using hA2 j
      · ext i j; rfl
  rw [← himg, Set.ncard_image_of_injective _ hf_inj, Set.ncard_coe_finset]

private lemma Mfin_zero_card : (Mfin 0).card = 1 := by
  have : Mfin 0 = Finset.univ := by
    ext A
    simp [Mfin]
  rw [this, Finset.card_univ]
  exact Fintype.card_eq_one_iff.mpr ⟨fun _ _ => 0, fun f => by ext i; exact Fin.elim0 i⟩

private lemma Mfin_one_card : (Mfin 1).card = 1 := by
  have h1 : Mfin 1 = {Matrix.of (fun _ _ => (1 : Fin 2))} := by
    ext A
    simp only [Mfin, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨_, h2⟩
      ext i j
      fin_cases i; fin_cases j
      have h := h2 0
      simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton] at h
      simpa using h
    · rintro rfl
      exact ⟨fun _ _ => rfl, fun j => by fin_cases j; simp⟩
  rw [h1, Finset.card_singleton]

open Classical in
private lemma Mfin_recurrence (n : ℕ) (hn : n ≥ 1) :
    (Mfin (n + 1)).card = (Mfin n).card + n * (Mfin (n - 1)).card := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [Nat.succ_sub_one]
  let Mfix := (Mfin (m + 2)).filter (fun A => A (Fin.last (m + 1)) (Fin.last (m + 1)) = 1)
  let Mpair := (Mfin (m + 2)).filter (fun A => A (Fin.last (m + 1)) (Fin.last (m + 1)) ≠ 1)
  have h_split : (Mfin (m + 2)).card = Mfix.card + Mpair.card := by
    rw [← Finset.card_filter_add_card_filter_not (s := Mfin (m + 2))
      (p := fun A => A (Fin.last (m + 1)) (Fin.last (m + 1)) = 1)]
  rw [h_split]
  have h_fix_card : Mfix.card = (Mfin (m + 1)).card := by
    refine Finset.card_bij (fun A _ => Matrix.of (fun i j => A i.castSucc j.castSucc)) ?_ ?_ ?_
    · intro A hA
      simp only [Mfix, Finset.mem_filter, Mfin, Finset.mem_univ, true_and] at hA
      rcases hA with ⟨⟨hsym, hsum⟩, hlast⟩
      rw [mem_Mfin]
      refine ⟨fun i j => hsym i.castSucc j.castSucc, fun j => ?_⟩
      have h1 := hsum j.castSucc
      rw [Fin.sum_univ_castSucc] at h1
      have h_last_col : (A (Fin.last (m + 1)) j.castSucc : ℕ) = 0 := by
        have h_all := hsum (Fin.last (m + 1))
        rw [Fin.sum_univ_castSucc] at h_all
        have h1' : (A (Fin.last (m + 1)) (Fin.last (m + 1)) : ℕ) = 1 := by simp [hlast]
        have h_sum0 : ∑ i : Fin (m + 1), (A i.castSucc (Fin.last (m + 1)) : ℕ) = 0 := by omega
        have hj0 := Finset.sum_eq_zero_iff.mp h_sum0 j (Finset.mem_univ j)
        rw [hsym] at hj0
        exact hj0
      simp only [Matrix.of_apply]
      omega
    · intro A hA B hB hab
      simp only [Mfix, Finset.mem_filter, Mfin, Finset.mem_univ, true_and] at hA hB
      ext i j
      refine Fin.lastCases ?_ (fun i' => Fin.lastCases ?_ (fun j' => ?_) j) i
      · refine Fin.lastCases ?_ (fun j' => ?_) j
        · rw [hA.2, hB.2]
        · have h_zero : ∀ C ∈ Mfix, (C (Fin.last (m + 1)) j'.castSucc : ℕ) = 0 := by
            intro C hC
            simp only [Mfix, Finset.mem_filter, Mfin, Finset.mem_univ, true_and] at hC
            have h_all := hC.1.2 (Fin.last (m + 1))
            rw [Fin.sum_univ_castSucc] at h_all
            have h1' : (C (Fin.last (m + 1)) (Fin.last (m + 1)) : ℕ) = 1 := by simp [hC.2]
            have h_sum0 : ∑ i : Fin (m + 1), (C i.castSucc (Fin.last (m + 1)) : ℕ) = 0 := by omega
            have hj0 := Finset.sum_eq_zero_iff.mp h_sum0 j' (Finset.mem_univ j')
            rwa [hC.1.1] at hj0
          have hA0 := h_zero A (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA.1⟩, hA.2⟩)
          have hB0 := h_zero B (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB.1⟩, hB.2⟩)
          exact hA0.trans hB0.symm
      · have h_zero : ∀ C ∈ Mfix, (C i'.castSucc (Fin.last (m + 1)) : ℕ) = 0 := by
          intro C hC
          simp only [Mfix, Finset.mem_filter, Mfin, Finset.mem_univ, true_and] at hC
          have h_all := hC.1.2 (Fin.last (m + 1))
          rw [Fin.sum_univ_castSucc] at h_all
          have h1' : (C (Fin.last (m + 1)) (Fin.last (m + 1)) : ℕ) = 1 := by simp [hC.2]
          have h_sum0 : ∑ i : Fin (m + 1), (C i.castSucc (Fin.last (m + 1)) : ℕ) = 0 := by omega
          exact Finset.sum_eq_zero_iff.mp h_sum0 i' (Finset.mem_univ i')
        have hA0 := h_zero A (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA.1⟩, hA.2⟩)
        have hB0 := h_zero B (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB.1⟩, hB.2⟩)
        exact hA0.trans hB0.symm
      · exact congr_arg Fin.val (congr_fun (congr_fun hab i') j')
    · intro B hB
      simp only [Mfin, Finset.mem_filter, Finset.mem_univ, true_and] at hB
      let A : Matrix (Fin (m + 2)) (Fin (m + 2)) (Fin 2) := fun i j =>
        Fin.lastCases (Fin.lastCases 1 (fun _ => 0) j)
          (fun i' => Fin.lastCases 0 (fun j' => B i' j') j) i
      refine ⟨A, ?_, ?_⟩
      · simp only [Mfix, Finset.mem_filter, Mfin, Finset.mem_univ, true_and]
        refine ⟨⟨fun i j => ?_, fun j => ?_⟩, by simp [A]⟩
        · refine Fin.lastCases ?_ (fun i' => Fin.lastCases ?_ (fun j' => ?_) j) i
          · refine Fin.lastCases rfl (fun j' => by simp [A]) j
          · simp [A]
          · simp [A, hB.1 i' j']
        · refine Fin.lastCases ?_ (fun j' => ?_) j
          · simp [A, Fin.sum_univ_castSucc]
          · simp [A, Fin.sum_univ_castSucc, hB.2 j']
      · ext i j; simp [A]
  have h_pair_card : Mpair.card = (m + 1) * (Mfin m).card := by
    rw [← Fintype.card_coe Mpair]
    have h_card_prod : (m + 1) * (Mfin m).card = Fintype.card (Fin (m + 1) × Mfin m) := by
      simp [Fintype.card_prod, Fintype.card_fin]
    rw [h_card_prod]
    refine Fintype.card_congr ?_
    have h_unique_k : ∀ A ∈ Mpair, ∃! k : Fin (m + 1), A k.castSucc (Fin.last (m + 1)) = 1 := by
      intro A hA
      simp only [Mpair, Finset.mem_filter, Mfin, Finset.mem_univ, true_and] at hA
      have h_all := hA.1.2 (Fin.last (m + 1))
      rw [Fin.sum_univ_castSucc] at h_all
      have h0 : (A (Fin.last (m + 1)) (Fin.last (m + 1)) : ℕ) = 0 := by
        have := (A (Fin.last (m + 1)) (Fin.last (m + 1))).isLt
        have hne : (A (Fin.last (m + 1)) (Fin.last (m + 1)) : ℕ) ≠ 1 := fun h => hA.2 (Fin.ext h)
        omega
      rw [h0, add_zero] at h_all
      have hex : ∃ k : Fin (m + 1), (A k.castSucc (Fin.last (m + 1)) : ℕ) = 1 := by
        by_contra hno
        push Not at hno
        have hle0 : ∀ k : Fin (m + 1), (A k.castSucc (Fin.last (m + 1)) : ℕ) = 0 := by
          intro k
          have := (A k.castSucc (Fin.last (m + 1))).isLt
          have := hno k
          omega
        have hsum0 : ∑ k : Fin (m + 1), (A k.castSucc (Fin.last (m + 1)) : ℕ) = 0 :=
          Finset.sum_eq_zero (fun k _ => hle0 k)
        omega
      rcases hex with ⟨k, hk⟩
      refine ⟨k, Fin.ext hk, fun k' hk' => ?_⟩
      by_contra hne
      have hle : (A k.castSucc (Fin.last (m + 1)) : ℕ) + (A k'.castSucc (Fin.last (m + 1)) : ℕ) ≤
          ∑ i : Fin (m + 1), (A i.castSucc (Fin.last (m + 1)) : ℕ) := by
        let g : Fin (m + 1) → ℕ := fun i => (A i.castSucc (Fin.last (m + 1)) : ℕ)
        calc g k + g k' = ∑ i ∈ ({k, k'} : Finset (Fin (m + 1))), g i := by
              rw [Finset.sum_pair (Ne.symm hne)]
          _ ≤ ∑ i : Fin (m + 1), g i :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
      have hk'1 : (A k'.castSucc (Fin.last (m + 1)) : ℕ) = 1 := by simp [hk']
      omega
    choose k_of hk_of_spec hk_of_uniq using fun (A : Mpair) => h_unique_k A.1 A.2
    refine
      { toFun := fun ⟨A, hA⟩ =>
          let k := k_of ⟨A, hA⟩
          ⟨k, ⟨Matrix.of (fun i j => A (k.succAbove i).castSucc (k.succAbove j).castSucc), ?_⟩⟩
        invFun := fun ⟨k, ⟨B, hB⟩⟩ =>
          ⟨Matrix.of (fun i j =>
            Fin.lastCases
              (Fin.lastCases 0 (fun j' => if j' = k then 1 else 0) j)
              (fun i' => Fin.lastCases (if i' = k then 1 else 0)
                (fun j' => if hi' : i' = k then 0 else if hj' : j' = k then 0 else
                  B (removeFin k i' hi') (removeFin k j' hj')) j) i), ?_⟩
        left_inv := ?_
        right_inv := ?_ }
    · rw [mem_Mfin]
      have hA' := (Finset.mem_filter.mp hA).1
      rw [mem_Mfin] at hA'
      refine ⟨fun i j => hA'.1 _ _, fun j => ?_⟩
      have hsum := hA'.2 (k_of ⟨A, hA⟩ |>.succAbove j).castSucc
      rw [Fin.sum_univ_castSucc] at hsum
      have hk_spec : A (k_of ⟨A, hA⟩).castSucc (Fin.last (m + 1)) = 1 := hk_of_spec ⟨A, hA⟩
      have hk_col : (A (k_of ⟨A, hA⟩).castSucc (Fin.last (m + 1)) : ℕ) = 1 := by rw [hk_spec]; rfl
      have h_last0 : (A (Fin.last (m + 1)) (k_of ⟨A, hA⟩ |>.succAbove j).castSucc : ℕ) = 0 := by
        rw [hA'.1]
        by_contra hne
        have hlt := (A (k_of ⟨A, hA⟩ |>.succAbove j).castSucc (Fin.last (m + 1))).isLt
        have h1 : A (k_of ⟨A, hA⟩ |>.succAbove j).castSucc (Fin.last (m + 1)) = 1 :=
          Fin.ext (by omega)
        exact Fin.succAbove_ne (k_of ⟨A, hA⟩) j (hk_of_uniq ⟨A, hA⟩ _ h1)
      have h_k0 : (A (k_of ⟨A, hA⟩).castSucc (k_of ⟨A, hA⟩ |>.succAbove j).castSucc : ℕ) = 0 := by
        have hsum_k := hA'.2 (k_of ⟨A, hA⟩).castSucc
        rw [Fin.sum_univ_castSucc] at hsum_k
        have hlast_k : (A (Fin.last (m + 1)) (k_of ⟨A, hA⟩).castSucc : ℕ) = 1 := by
          rw [hA'.1]; exact hk_col
        have hsum0 : ∑ i : Fin (m + 1), (A i.castSucc (k_of ⟨A, hA⟩).castSucc : ℕ) = 0 := by omega
        have hi0 := Finset.sum_eq_zero_iff.mp hsum0 (k_of ⟨A, hA⟩ |>.succAbove j) (Finset.mem_univ _)
        rw [hA'.1] at hi0
        exact hi0
      rw [h_last0, add_zero] at hsum
      rw [Fin.sum_univ_succAbove _ (k_of ⟨A, hA⟩)] at hsum
      rw [h_k0, zero_add] at hsum
      simpa [Matrix.of_apply] using hsum
    · dsimp only [Mpair]
      rw [Finset.mem_filter, mem_Mfin]
      rw [mem_Mfin] at hB
      refine ⟨⟨fun i j => ?_, fun j => ?_⟩, by simp [Matrix.of_apply]⟩
      · refine Fin.lastCases ?_ (fun i' => Fin.lastCases ?_ (fun j' => ?_) j) i
        · refine Fin.lastCases rfl (fun j' => by simp [Matrix.of_apply]) j
        · simp [Matrix.of_apply]
        · simp only [Matrix.of_apply, Fin.lastCases_castSucc]
          by_cases hi' : i' = k <;> by_cases hj' : j' = k <;> simp [hi', hj', hB.1]
      · refine Fin.lastCases ?_ (fun j' => ?_) j
        · rw [Fin.sum_univ_castSucc]
          simp [Matrix.of_apply, apply_ite Fin.val]
        · by_cases hj' : j' = k
          · subst hj'
            rw [Fin.sum_univ_castSucc]
            simp [Matrix.of_apply, apply_ite Fin.val]
          · rw [Fin.sum_univ_castSucc, Fin.sum_univ_succAbove _ k]
            simp [Matrix.of_apply, hj', removeFin_succAbove, hB.2]
    · intro ⟨A, hA⟩
      ext i j
      simp only [Finset.coe_sort_coe]
      have hA_mem := (Finset.mem_filter.mp hA).1
      simp only [Mfin, Finset.mem_filter, Finset.mem_univ, true_and] at hA_mem
      have hA_ne1 : A (Fin.last (m + 1)) (Fin.last (m + 1)) ≠ 1 := (Finset.mem_filter.mp hA).2
      have hA_last0 : A (Fin.last (m + 1)) (Fin.last (m + 1)) = 0 := by
        have := (A (Fin.last (m + 1)) (Fin.last (m + 1))).isLt
        have hne : (A (Fin.last (m + 1)) (Fin.last (m + 1)) : ℕ) ≠ 1 := fun h => hA_ne1 (Fin.ext h)
        exact Fin.ext (by omega)
      set k := k_of ⟨A, hA⟩
      have hk_spec : A k.castSucc (Fin.last (m + 1)) = 1 := hk_of_spec ⟨A, hA⟩
      have h_col_k : ∀ i' : Fin (m + 1), i' ≠ k → A i'.castSucc (Fin.last (m + 1)) = 0 := by
        intro i' hi'
        by_contra hne
        have := (A i'.castSucc (Fin.last (m + 1))).isLt
        have h1 : A i'.castSucc (Fin.last (m + 1)) = 1 := Fin.ext (by omega)
        exact hi' (hk_of_uniq ⟨A, hA⟩ i' h1)
      have h_row_k0 : ∀ j' : Fin (m + 1), A k.castSucc j'.castSucc = 0 := by
        intro j'
        have hsum_k := hA_mem.2 k.castSucc
        rw [Fin.sum_univ_castSucc] at hsum_k
        have hlast_k : (A (Fin.last (m + 1)) k.castSucc : ℕ) = 1 := by
          rw [hA_mem.1]; simp [hk_spec]
        have hsum0 : ∑ i' : Fin (m + 1), (A i'.castSucc k.castSucc : ℕ) = 0 := by omega
        have hj0 := Finset.sum_eq_zero_iff.mp hsum0 j' (Finset.mem_univ j')
        rw [hA_mem.1] at hj0
        exact Fin.ext hj0
      refine Fin.lastCases ?_ (fun i' => Fin.lastCases ?_ (fun j' => ?_) j) i
      · refine Fin.lastCases ?_ (fun j' => ?_) j
        · simp [Matrix.of_apply, hA_last0]
        · simp only [Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc]
          by_cases hj' : j' = k
          · subst hj'; rw [hA_mem.1, hk_spec]; simp
          · rw [hA_mem.1, h_col_k j' hj']; simp [hj']
      · simp only [Matrix.of_apply, Fin.lastCases_castSucc, Fin.lastCases_last]
        by_cases hi' : i' = k
        · subst hi'; rw [hk_spec]; simp
        · rw [h_col_k i' hi']; simp [hi']
      · simp only [Matrix.of_apply, Fin.lastCases_castSucc]
        by_cases hi' : i' = k
        · subst hi'; simp [h_row_k0 j']
        · by_cases hj' : j' = k
          · subst hj'; have h := h_row_k0 i'; rw [hA_mem.1] at h; simp [h]
          · simp [hi', hj', succAbove_removeFin]
    · intro ⟨k, ⟨B, hB⟩⟩
      let A_inv_val : Matrix (Fin (m + 2)) (Fin (m + 2)) (Fin 2) := Matrix.of (fun i j =>
        Fin.lastCases (Fin.lastCases 0 (fun j' => if j' = k then 1 else 0) j)
          (fun i' => Fin.lastCases (if i' = k then 1 else 0)
            (fun j' => if hi' : i' = k then 0 else if hj' : j' = k then 0 else
              B (removeFin k i' hi') (removeFin k j' hj')) j) i)
      have hk_eq : k_of ⟨A_inv_val, by
          simp only [Mpair, Finset.mem_filter, mem_Mfin]
          simp only [mem_Mfin] at hB
          refine ⟨⟨fun i j => ?_, fun j => ?_⟩, by simp [A_inv_val, Matrix.of_apply]⟩
          · refine Fin.lastCases ?_ (fun i' => Fin.lastCases ?_ (fun j' => ?_) j) i
            · refine Fin.lastCases rfl (fun j' => by simp [A_inv_val, Matrix.of_apply]) j
            · simp [A_inv_val, Matrix.of_apply]
            · simp only [A_inv_val, Matrix.of_apply, Fin.lastCases_castSucc]
              by_cases hi' : i' = k <;> by_cases hj' : j' = k <;> simp [hi', hj', hB.1]
          · refine Fin.lastCases ?_ (fun j' => ?_) j
            · rw [Fin.sum_univ_castSucc]
              simp [A_inv_val, Matrix.of_apply, apply_ite Fin.val]
            · by_cases hj' : j' = k
              · subst hj'
                rw [Fin.sum_univ_castSucc]
                simp [A_inv_val, Matrix.of_apply, apply_ite Fin.val]
              · have h_sum_m : (∑ x : Fin m, (A_inv_val (k.succAbove x).castSucc j'.castSucc : ℕ)) = 1 := by
                  have h_eq : ∀ x : Fin m, (A_inv_val (k.succAbove x).castSucc j'.castSucc : ℕ) = (B x (removeFin k j' hj') : ℕ) := by
                    intro x
                    simp [A_inv_val, Matrix.of_apply, Fin.succAbove_ne, hj', removeFin_succAbove]
                  simp_rw [h_eq]
                  exact hB.2 (removeFin k j' hj')
                rw [Fin.sum_univ_castSucc, Fin.sum_univ_succAbove _ k]
                have h_k_zero : (A_inv_val k.castSucc j'.castSucc : ℕ) = 0 := by
                  simp [A_inv_val, Matrix.of_apply]
                have h_last_zero : (A_inv_val (Fin.last (m + 1)) j'.castSucc : ℕ) = 0 := by
                  simp [A_inv_val, Matrix.of_apply, hj']
                rw [h_k_zero, h_last_zero, zero_add, add_zero]
                exact h_sum_m⟩ = k := by
        apply Eq.symm
        apply hk_of_uniq
        simp [A_inv_val, Matrix.of_apply]
      apply Prod.ext hk_eq
      apply Subtype.ext
      dsimp only
      rw [hk_eq]
      ext i j
      simp [A_inv_val, Matrix.of_apply, Fin.succAbove_ne, removeFin_succAbove]
  rw [h_fix_card, h_pair_card]

private noncomputable def cCoeff (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (n / 2 + 1), (n ! : ℝ) / (((n - 2 * j)! : ℝ) * (j ! : ℝ) * 2 ^ j)

private lemma cCoeff_zero : cCoeff 0 = 1 := by
  simp [cCoeff]

private lemma cCoeff_one : cCoeff 1 = 1 := by
  simp [cCoeff]

private lemma cCoeff_recurrence (n : ℕ) :
    cCoeff (n + 2) = cCoeff (n + 1) + ((n : ℝ) + 1) * cCoeff n := by
  simp only [cCoeff]
  have h_split : ∀ j ∈ Finset.range ((n + 2) / 2 + 1),
      ((n + 2)! : ℝ) / (((n + 2 - 2 * j)! : ℝ) * (j ! : ℝ) * 2 ^ j) =
      ((n + 2 - 2 * j : ℕ) : ℝ) * ((n + 1)! : ℝ) / (((n + 2 - 2 * j)! : ℝ) * (j ! : ℝ) * 2 ^ j) +
      (2 * (j : ℝ)) * ((n + 1)! : ℝ) / (((n + 2 - 2 * j)! : ℝ) * (j ! : ℝ) * 2 ^ j) := by
    intro j hj
    rw [Finset.mem_range] at hj
    have h2j : 2 * j ≤ n + 2 := by omega
    have hfac : ((n + 2)! : ℝ) = ((n : ℝ) + 2) * ((n + 1)! : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have h_eq : ((n : ℝ) + 2) = ((n + 2 - 2 * j : ℕ) : ℝ) + 2 * (j : ℝ) := by
      rw [Nat.cast_sub h2j]; push_cast; ring
    rw [hfac, h_eq]
    ring
  rw [Finset.sum_congr rfl h_split, Finset.sum_add_distrib]
  have h_term1 : ∑ j ∈ Finset.range ((n + 2) / 2 + 1),
      ((n + 2 - 2 * j : ℕ) : ℝ) * ((n + 1)! : ℝ) / (((n + 2 - 2 * j)! : ℝ) * (j ! : ℝ) * 2 ^ j) =
      ∑ j ∈ Finset.range ((n + 1) / 2 + 1),
        ((n + 1)! : ℝ) / (((n + 1 - 2 * j)! : ℝ) * (j ! : ℝ) * 2 ^ j) := by
    have h_term_eq : ∀ j, 2 * j ≤ n + 1 →
        ((n + 2 - 2 * j : ℕ) : ℝ) * ((n + 1)! : ℝ) / (((n + 2 - 2 * j)! : ℝ) * (j ! : ℝ) * 2 ^ j) =
        ((n + 1)! : ℝ) / (((n + 1 - 2 * j)! : ℝ) * (j ! : ℝ) * 2 ^ j) := by
      intro j hj
      have h_sub : n + 2 - 2 * j = (n + 1 - 2 * j) + 1 := by omega
      have h_fac : ((n + 2 - 2 * j : ℕ)! : ℝ) = ((n + 1 - 2 * j : ℕ) + 1 : ℝ) * ((n + 1 - 2 * j : ℕ)! : ℝ) := by
        rw [h_sub, Nat.factorial_succ]
        push_cast
        ring
      rw [h_fac, h_sub]
      push_cast
      have hne : ((n + 1 - 2 * j : ℕ) : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hne]
    by_cases h_even : 2 ∣ (n + 2)
    · have h_range : (n + 2) / 2 + 1 = ((n + 1) / 2 + 1) + 1 := by omega
      rw [h_range, Finset.sum_range_succ]
      have h_last : ((n + 2 - 2 * ((n + 1) / 2 + 1) : ℕ) : ℝ) = 0 := by
        have : n + 2 - 2 * ((n + 1) / 2 + 1) = 0 := by omega
        rw [this]; simp
      rw [h_last, zero_mul, zero_div, add_zero]
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_range] at hj
      exact h_term_eq j (by omega)
    · have h_range : (n + 2) / 2 + 1 = (n + 1) / 2 + 1 := by omega
      rw [h_range]
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_range] at hj
      exact h_term_eq j (by omega)
  have h_term2 : ∑ j ∈ Finset.range ((n + 2) / 2 + 1),
      (2 * (j : ℝ)) * ((n + 1)! : ℝ) / (((n + 2 - 2 * j)! : ℝ) * (j ! : ℝ) * 2 ^ j) =
      ((n : ℝ) + 1) * ∑ j ∈ Finset.range (n / 2 + 1),
        (n ! : ℝ) / (((n - 2 * j)! : ℝ) * (j ! : ℝ) * 2 ^ j) := by
    have h_range : (n + 2) / 2 + 1 = (n / 2 + 1) + 1 := by omega
    rw [h_range, Finset.sum_range_succ', Finset.mul_sum]
    simp only [Nat.cast_zero, mul_zero, zero_mul, zero_div, add_zero]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    have hsub : n + 2 - 2 * (j + 1) = n - 2 * j := by omega
    rw [hsub, Nat.factorial_succ (n), Nat.factorial_succ j, pow_succ]
    push_cast
    have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hj1]
  rw [h_term1, h_term2]

private lemma exp_series_identity (x : ℝ) :
    (∑' n : ℕ, cCoeff n * (x ^ n / (n ! : ℝ))) = Real.exp (x + x ^ 2 / 2) := by
  let f : ℕ → ℝ := fun i => x ^ i / (i ! : ℝ)
  let g : ℕ → ℝ := fun j => (x ^ 2 / 2) ^ j / (j ! : ℝ)
  have h_exp1 : HasSum f (Real.exp x) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp x
  have h_exp2 : HasSum g (Real.exp (x ^ 2 / 2)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (x ^ 2 / 2)
  have h_sum1 : Summable (fun i : ℕ => ‖f i‖) :=
    (Real.summable_pow_div_factorial x).norm
  have h_sum2 : Summable (fun j : ℕ => ‖g j‖) :=
    (Real.summable_pow_div_factorial (x ^ 2 / 2)).norm
  have h_summable : Summable (fun p : ℕ × ℕ => f p.1 * g p.2) :=
    summable_mul_of_summable_norm h_sum1 h_sum2
  have h_prod : HasSum (fun p : ℕ × ℕ => f p.1 * g p.2) (Real.exp x * Real.exp (x ^ 2 / 2)) :=
    h_exp1.mul h_exp2 h_summable
  let e : (Σ n : ℕ, Fin (n / 2 + 1)) ≃ ℕ × ℕ :=
    { toFun := fun ⟨n, j⟩ => (n - 2 * j.1, j.1)
      invFun := fun (i, j) => ⟨i + 2 * j, ⟨j, by omega⟩⟩
      left_inv := fun ⟨n, j⟩ => by
        have hj : 2 * j.1 ≤ n := by have := j.isLt; omega
        refine Sigma.ext (Nat.sub_add_cancel hj) ?_
        exact (Fin.heq_ext_iff (congrArg (fun m => m / 2 + 1) (Nat.sub_add_cancel hj))).mpr rfl
      right_inv := fun (i, j) => by ext <;> simp }
  have h_sigma : HasSum (fun s : Σ n : ℕ, Fin (n / 2 + 1) => f (s.1 - 2 * s.2.1) * g s.2.1)
      (Real.exp (x + x ^ 2 / 2)) := by
    rw [Real.exp_add]
    exact e.hasSum_iff.mpr h_prod
  have h_final : HasSum (fun n : ℕ => ∑ j : Fin (n / 2 + 1), f (n - 2 * j.1) * g j.1)
      (Real.exp (x + x ^ 2 / 2)) :=
    h_sigma.sigma (fun n => hasSum_fintype _)
  have h_term_eq : ∀ n : ℕ, ∑ j : Fin (n / 2 + 1), f (n - 2 * j.1) * g j.1 =
      cCoeff n * (x ^ n / (n ! : ℝ)) := by
    intro n
    dsimp only [f, g]
    rw [cCoeff, Fin.sum_univ_eq_sum_range (n := n / 2 + 1)
      (f := fun j => (x ^ (n - 2 * j) / ((n - 2 * j)! : ℝ)) * ((x ^ 2 / 2) ^ j / (j ! : ℝ))),
      Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    have h2j : 2 * j ≤ n := by omega
    have hpow : x ^ (n - 2 * j) * (x ^ 2) ^ j = x ^ n := by
      rw [← pow_mul, ← pow_add, Nat.sub_add_cancel h2j]
    have hn_fac : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hsub_fac : ((n - 2 * j)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hj_fac : (j ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    rw [div_pow, ← hpow]
    field_simp [hn_fac, hsub_fac, hj_fac]
  simp_rw [h_term_eq] at h_final
  exact h_final.tsum_eq

theorem proof (S : ℕ → ℤ)
    (hS0 : S 0 = 1)
    (hSn : ∀ n ≥ 1, S n = {A : Matrix (Fin n) (Fin n) ℕ | (∀ i j, A i j = A j i) ∧ (∀ j, (∑ i, A i j) = 1)}.ncard) :
    (∀ n ≥ 1, S (n + 1) = S n + n * S (n - 1)) ∧
    (∀ x : ℝ, (∑' n : ℕ, S n * (x ^ n / (n)!)) = Real.exp (x + x ^ 2 / 2)) := by
  have hS_eq_Mfin : ∀ n : ℕ, S n = (Mfin n).card := by
    intro n
    rcases n with _ | n
    · rw [hS0, Mfin_zero_card]; norm_num
    · rw [hSn (n + 1) (by omega)]
      change (Mset (n + 1)).ncard = ((Mfin (n + 1)).card : ℤ)
      rw [Mset_ncard_eq]
  have h_rec : ∀ n ≥ 1, S (n + 1) = S n + n * S (n - 1) := by
    intro n hn
    rw [hS_eq_Mfin (n + 1), hS_eq_Mfin n, hS_eq_Mfin (n - 1), Mfin_recurrence n hn]
    push_cast
    ring
  refine ⟨h_rec, fun x => ?_⟩
  have hS_eq_c : ∀ n : ℕ, (S n : ℝ) = cCoeff n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rcases n with _ | _ | n
      · rw [hS0, cCoeff_zero]; norm_num
      · rw [hS_eq_Mfin 1, Mfin_one_card, cCoeff_one]; norm_num
      · have h1 := h_rec (n + 1) (by omega)
        have h1_real : (S (n + 2) : ℝ) = (S (n + 1) : ℝ) + ((n : ℝ) + 1) * (S n : ℝ) := by
          exact_mod_cast h1
        rw [h1_real, ih (n + 1) (by omega), ih n (by omega), cCoeff_recurrence n]
  simp_rw [hS_eq_c]
  exact exp_series_identity x

end Thsis.Unit46

