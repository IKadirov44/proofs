import Statements.PutnamBench.Putnam1994A6

open Classical Filter Topology
open PutnamBench

namespace Thsis.Unit178

private lemma image_eq_of_perm_comp {α : Type*} (p q : Equiv.Perm α) (S : Set α)
    (hp : (p : α → α) '' S = S) (hq : (q : α → α) '' S = S) :
    ((p * q : Equiv.Perm α) : α → α) '' S = S := by
  rw [Equiv.Perm.coe_mul, Set.image_comp, hq, hp]

/-- Unit 178: PutnamBench.putnam_1994_a6 (Putnam 1994 A6). Prove exactly this statement; do not change it. -/
theorem proof (f : Fin 10 → Equiv.Perm ℤ)
(mijcomp : ℕ → (ℕ → Fin 10) → ℕ → (ℤ → ℤ))
(F : Finset (ℤ → ℤ))
(hf: ∀ n : ℤ, ∃ m : ℕ, ∃ i : ℕ → Fin 10, m ≥ 1 ∧ (mijcomp m i 0) 0 = n)
(hmijcomp : ∀ m ≥ 1, ∀ (i : ℕ → Fin 10) (j : Fin m), mijcomp m i j = if (j = m - 1) then (f (i j) : ℤ → ℤ) else (f (i j) ∘ mijcomp m i (j + 1)))
(hF : F = {g : ℤ → ℤ | ∃ e : Fin 10 → Fin 2, g = (f 0)^[e 0] ∘ (f 1)^[e 1] ∘ (f 2)^[e 2] ∘ (f 3)^[e 3] ∘ (f 4)^[e 4] ∘ (f 5)^[e 5] ∘ (f 6)^[e 6] ∘ (f 7)^[e 7] ∘ (f 8)^[e 8] ∘ (f 9)^[e 9]})
: ∀ A : Finset ℤ, A.Nonempty → {g ∈ F | g '' A = A}.card ≤ 512 := by
  intro A hAne
  have hnotall : ∃ k : Fin 10, (f k : ℤ → ℤ) '' (A : Set ℤ) ≠ (A : Set ℤ) := by
    by_contra hall
    push Not at hall
    have hmij : ∀ m ≥ 1, ∀ (i : ℕ → Fin 10) (d : ℕ) (j : ℕ),
        j + d = m → d ≥ 1 →
        Function.Bijective (mijcomp m i j) ∧ (mijcomp m i j) '' (A : Set ℤ) = (A : Set ℤ) := by
      intro m hm i d
      induction d with
      | zero => intro j _ hd; omega
      | succ d ih =>
        intro j hjd _
        by_cases hd0 : d = 0
        · subst hd0
          have hj_lt : j < m := by omega
          have hspec := hmijcomp m hm i ⟨j, hj_lt⟩
          have hjeq : (⟨j, hj_lt⟩ : Fin m).val = m - 1 := by simp; omega
          rw [if_pos hjeq] at hspec
          rw [hspec]
          exact ⟨(f (i j)).bijective, hall (i j)⟩
        · have hj_lt : j < m := by omega
          have hspec := hmijcomp m hm i ⟨j, hj_lt⟩
          have hjne : ¬((⟨j, hj_lt⟩ : Fin m).val = m - 1) := by simp; omega
          rw [if_neg hjne] at hspec
          have hnext := ih (j + 1) (by omega) (by omega)
          rw [hspec]
          refine ⟨(f (i j)).bijective.comp hnext.1, ?_⟩
          rw [Set.image_comp, hnext.2, hall (i j)]
    rcases hAne with ⟨a₀, ha₀⟩
    rcases hf a₀ with ⟨m₀, i₀, hm₀, ha₀_eq⟩
    have hbij0 := hmij m₀ hm₀ i₀ m₀ 0 (by omega) hm₀
    have h0_mem : (0 : ℤ) ∈ (A : Set ℤ) := by
      have ha₀_in : a₀ ∈ (mijcomp m₀ i₀ 0) '' (A : Set ℤ) := by
        rw [hbij0.2]
        exact ha₀
      rcases ha₀_in with ⟨x, hx, hx_eq⟩
      have hxeq0 : x = 0 := hbij0.1.1 (hx_eq.trans ha₀_eq.symm)
      subst hxeq0
      exact hx
    have huniv : ∀ n : ℤ, n ∈ A := by
      intro n
      rcases hf n with ⟨m, i, hm, hn_eq⟩
      have hbi := hmij m hm i m 0 (by omega) hm
      have hn_in : n ∈ (mijcomp m i 0) '' (A : Set ℤ) := ⟨0, h0_mem, hn_eq⟩
      rw [hbi.2] at hn_in
      exact hn_in
    obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset A
    exact hn (huniv n)
  let Kset : Finset (Fin 10) := Finset.univ.filter (fun k => (f k : ℤ → ℤ) '' (A : Set ℤ) ≠ (A : Set ℤ))
  have hKset_ne : Kset.Nonempty := by
    rcases hnotall with ⟨k, hk⟩
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
  let k : Fin 10 := Kset.max' hKset_ne
  have hk_ne : (f k : ℤ → ℤ) '' (A : Set ℤ) ≠ (A : Set ℤ) :=
    (Finset.mem_filter.mp (Finset.max'_mem Kset hKset_ne)).2
  have hk_gt : ∀ j : Fin 10, k < j → (f j : ℤ → ℤ) '' (A : Set ℤ) = (A : Set ℤ) := by
    intro j hj
    by_contra hne
    have hj_mem : j ∈ Kset := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩
    have hj_le : j ≤ k := Finset.le_max' Kset j hj_mem
    exact (not_le_of_gt hj) hj_le
  let step : Fin 10 → (Fin 10 → Fin 2) → Equiv.Perm ℤ :=
    fun i e => if e i = 1 then f i else 1
  let prodList : List (Fin 10) → (Fin 10 → Fin 2) → Equiv.Perm ℤ :=
    fun l e => l.foldr (fun i acc => step i e * acc) 1
  have hprod_append : ∀ l₁ l₂ e, prodList (l₁ ++ l₂) e = prodList l₁ e * prodList l₂ e := by
    intro l₁ l₂ e
    induction l₁ with
    | nil => simp [prodList]
    | cons a t ih =>
      simp only [prodList, List.cons_append, List.foldr_cons] at ih ⊢
      rw [ih, mul_assoc]
  have hprod_congr : ∀ l e₁ e₂, (∀ i ∈ l, e₁ i = e₂ i) → prodList l e₁ = prodList l e₂ := by
    intro l e₁ e₂ heq
    induction l with
    | nil => rfl
    | cons a t ih =>
      simp only [prodList, List.foldr_cons]
      have ha : step a e₁ = step a e₂ := by
        simp [step, heq a List.mem_cons_self]
      have ht : prodList t e₁ = prodList t e₂ := ih fun i hi => heq i (List.mem_cons_of_mem _ hi)
      dsimp only [prodList] at ht
      rw [ha, ht]
  have hG_coe : ∀ e : Fin 10 → Fin 2,
      ((prodList (List.finRange 10) e : Equiv.Perm ℤ) : ℤ → ℤ) =
      (f 0)^[e 0] ∘ (f 1)^[e 1] ∘ (f 2)^[e 2] ∘ (f 3)^[e 3] ∘ (f 4)^[e 4] ∘
      (f 5)^[e 5] ∘ (f 6)^[e 6] ∘ (f 7)^[e 7] ∘ (f 8)^[e 8] ∘ (f 9)^[e 9] := by
    intro e
    have hstep_coe : ∀ i : Fin 10, ((step i e : Equiv.Perm ℤ) : ℤ → ℤ) = (f i)^[(e i : ℕ)] := by
      intro i
      dsimp only [step]
      by_cases h : e i = 1
      · simp [h]
      · have h0 : (e i : ℕ) = 0 := by
          have := (e i).isLt
          have h1 : (e i : ℕ) ≠ 1 := fun h1 => h (Fin.ext h1)
          omega
        simp [h, h0]
    have hfr : List.finRange 10 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] := by decide
    simp only [prodList, hfr, List.foldr_cons, List.foldr_nil, mul_one,
      Equiv.Perm.coe_mul, hstep_coe]
  let l₁ : List (Fin 10) := (List.finRange 10).filter (fun i => decide (i < k))
  let l₂ : List (Fin 10) := (List.finRange 10).filter (fun i => decide (k < i))
  have hsplit_all : ∀ k' : Fin 10, List.finRange 10 =
      (List.finRange 10).filter (fun i => decide (i < k')) ++ [k'] ++
      (List.finRange 10).filter (fun i => decide (k' < i)) := by
    intro k'
    fin_cases k' <;> decide
  have hsplit : List.finRange 10 = l₁ ++ [k] ++ l₂ := hsplit_all k
  have hl₁_lt : ∀ i ∈ l₁, i ≠ k := by
    intro i hi
    have hmem := List.mem_filter.mp hi
    exact ne_of_lt (of_decide_eq_true hmem.2)
  have hl₂_gt : ∀ i ∈ l₂, k < i ∧ i ≠ k := by
    intro i hi
    have hmem := List.mem_filter.mp hi
    have hgt := of_decide_eq_true hmem.2
    exact ⟨hgt, ne_of_gt hgt⟩
  have hR_img : ∀ l : List (Fin 10), (∀ i ∈ l, k < i) → ∀ e,
      ((prodList l e : Equiv.Perm ℤ) : ℤ → ℤ) '' (A : Set ℤ) = (A : Set ℤ) := by
    intro l hl e
    induction l with
    | nil => simp [prodList]
    | cons a t ih =>
      simp only [prodList, List.foldr_cons]
      have ha_img : ((step a e : Equiv.Perm ℤ) : ℤ → ℤ) '' (A : Set ℤ) = (A : Set ℤ) := by
        dsimp only [step]
        split_ifs
        · exact hk_gt a (hl a List.mem_cons_self)
        · simp
      have ht_img := ih fun i hi => hl i (List.mem_cons_of_mem _ hi)
      exact image_eq_of_perm_comp _ _ _ ha_img ht_img
  let flip : (Fin 10 → Fin 2) → (Fin 10 → Fin 2) :=
    fun e i => if i = k then 1 - e k else e i
  have hflip_inv : ∀ e, flip (flip e) = e := by
    intro e
    ext i
    dsimp only [flip]
    by_cases h : i = k
    · subst h
      simp only [↓reduceIte]
      by_cases hk : e k = 1
      · rw [hk]; decide
      · have h0 : e k = 0 := Fin.ext (by have := (e k).isLt; have : (e k : ℕ) ≠ 1 := fun h1 => hk (Fin.ext h1); omega)
        rw [h0]; decide
    · simp [h]
  have hflip_inj : Function.Injective flip :=
    fun e₁ e₂ h => by simpa [hflip_inv] using congrArg flip h
  let S : Finset (Fin 10 → Fin 2) :=
    Finset.univ.filter (fun e => ((prodList (List.finRange 10) e : Equiv.Perm ℤ) : ℤ → ℤ) '' (A : Set ℤ) = (A : Set ℤ))
  have hflip_not_mem : ∀ e ∈ S, flip e ∉ S := by
    intro e he hfe
    have he_eq : ((prodList (List.finRange 10) e : Equiv.Perm ℤ) : ℤ → ℤ) '' (A : Set ℤ) = (A : Set ℤ) :=
      (Finset.mem_filter.mp he).2
    have hfe_eq : ((prodList (List.finRange 10) (flip e) : Equiv.Perm ℤ) : ℤ → ℤ) '' (A : Set ℤ) = (A : Set ℤ) :=
      (Finset.mem_filter.mp hfe).2
    have hL_eq : prodList l₁ (flip e) = prodList l₁ e := by
      refine hprod_congr l₁ (flip e) e fun i hi => ?_
      simp [flip, hl₁_lt i hi]
    have hR_e : ((prodList l₂ e : Equiv.Perm ℤ) : ℤ → ℤ) '' (A : Set ℤ) = (A : Set ℤ) :=
      hR_img l₂ (fun i hi => (hl₂_gt i hi).1) e
    have hR_fe : ((prodList l₂ (flip e) : Equiv.Perm ℤ) : ℤ → ℤ) '' (A : Set ℤ) = (A : Set ℤ) :=
      hR_img l₂ (fun i hi => (hl₂_gt i hi).1) (flip e)
    have hdecomp : ∀ e', prodList (List.finRange 10) e' =
        prodList l₁ e' * (step k e' * prodList l₂ e') := by
      intro e'
      rw [hsplit, hprod_append, hprod_append, mul_assoc]
      simp [prodList]
    rw [hdecomp e, Equiv.Perm.coe_mul, Set.image_comp, Equiv.Perm.coe_mul, Set.image_comp, hR_e] at he_eq
    rw [hdecomp (flip e), hL_eq, Equiv.Perm.coe_mul, Set.image_comp, Equiv.Perm.coe_mul, Set.image_comp, hR_fe] at hfe_eq
    have hinj : Function.Injective (prodList l₁ e : ℤ → ℤ) := (prodList l₁ e).injective
    have hstep_eq : ((step k e : Equiv.Perm ℤ) : ℤ → ℤ) '' (A : Set ℤ) =
        ((step k (flip e) : Equiv.Perm ℤ) : ℤ → ℤ) '' (A : Set ℤ) :=
      hinj.image_injective (he_eq.trans hfe_eq.symm)
    dsimp only [step, flip] at hstep_eq
    simp only [↓reduceIte] at hstep_eq
    by_cases h : e k = 1
    · have h1 : 1 - e k ≠ 1 := by rw [h]; decide
      simp [h] at hstep_eq
      exact hk_ne hstep_eq
    · have h0 : e k = 0 := by
        have := (e k).isLt
        have hne1 : (e k : ℕ) ≠ 1 := fun h1 => h (Fin.ext h1)
        exact Fin.ext (by omega)
      have h1 : 1 - e k = 1 := by rw [h0]; decide
      simp [h0] at hstep_eq
      exact hk_ne hstep_eq.symm
  have hS_le : S.card ≤ 512 := by
    have hsub : S.image flip ⊆ Finset.univ \ S := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨e, he, rfl⟩
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hflip_not_mem e he⟩
    have hcard_img : (S.image flip).card = S.card :=
      Finset.card_image_of_injective S hflip_inj
    have hle_sdiff : S.card ≤ (Finset.univ \ S).card := by
      rw [← hcard_img]
      exact Finset.card_le_card hsub
    have hsum : (Finset.univ \ S).card + S.card = (Finset.univ : Finset (Fin 10 → Fin 2)).card :=
      Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
    have huniv_card : (Finset.univ : Finset (Fin 10 → Fin 2)).card = 1024 := by
      simp
    omega
  have hF_sub : {g ∈ F | g '' A = A} ⊆ S.image (fun e => ((prodList (List.finRange 10) e : Equiv.Perm ℤ) : ℤ → ℤ)) := by
    intro g hg
    rcases Finset.mem_filter.mp hg with ⟨hgF, hgA⟩
    have hgF' : g ∈ (F : Set (ℤ → ℤ)) := Finset.mem_coe.mpr hgF
    rw [hF] at hgF'
    rcases hgF' with ⟨e, rfl⟩
    refine Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, ?_⟩, ?_⟩
    · rw [hG_coe]; exact hgA
    · exact hG_coe e
  exact le_trans (Finset.card_le_card hF_sub) (le_trans Finset.card_image_le hS_le)

end Thsis.Unit178
