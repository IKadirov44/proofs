import Statements.PutnamBench.Putnam1968A3

open Finset symmDiff
open PutnamBench

namespace Thsis.Unit57

private lemma castSucc_mem_image {n : ℕ} {S : Set (Fin n)} {x : Fin n} :
    x.castSucc ∈ Fin.castSucc '' S ↔ x ∈ S :=
  Fin.castSucc_injective n |>.mem_set_image

private lemma last_not_mem_castSucc_image {n : ℕ} (S : Set (Fin n)) :
    Fin.last n ∉ Fin.castSucc '' S := by
  rintro ⟨y, _, hy⟩
  have := congrArg Fin.val hy
  simp only [Fin.val_castSucc, Fin.val_last] at this
  omega

private lemma insert_symmDiff_insert_of_not_mem {β : Type*} {a : β} {A B : Set β}
    (haA : a ∉ A) (haB : a ∉ B) :
    insert a A ∆ insert a B = A ∆ B := by
  ext x
  simp only [Set.mem_symmDiff, Set.mem_insert_iff]
  by_cases hx : x = a
  · subst hx; simp [haA, haB]
  · simp [hx]

private lemma symmDiff_insert_of_not_mem {β : Type*} {a : β} {A : Set β} (ha : a ∉ A) :
    A ∆ insert a A = {a} := by
  ext x
  simp only [Set.mem_symmDiff, Set.mem_insert_iff, Set.mem_singleton_iff]
  by_cases hx : x = a
  · subst hx; simp [ha]
  · simp [hx]

private lemma gray_code_fin (n : ℕ) :
    ∃ s : Fin (2 ^ n) → Set (Fin n),
      s 0 = ∅ ∧
      (∀ t, ∃! i, s i = t) ∧
      (∀ i : Fin (2 ^ n), i.1 + 1 < 2 ^ n → (s i ∆ s (i + 1)).ncard = 1) := by
  induction n with
  | zero =>
    refine ⟨fun _ => ∅, rfl, fun t => ⟨0, ?_, fun i _ => Fin.ext (by omega)⟩, fun i hi => by simp at hi⟩
    ext x; exact Fin.elim0 x
  | succ n ih =>
    rcases ih with ⟨s, hs0, hs_uniq, hs_adj⟩
    let s' : Fin (2 ^ (n + 1)) → Set (Fin (n + 1)) := fun i =>
      if h : i.1 < 2 ^ n then
        Fin.castSucc '' s ⟨i.1, h⟩
      else
        insert (Fin.last n) (Fin.castSucc '' s ⟨2 ^ (n + 1) - 1 - i.1, by
          have := i.isLt
          have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
          omega⟩)
    refine ⟨s', ?_, ?_, ?_⟩
    · have h0 : (0 : Fin (2 ^ (n + 1))).1 < 2 ^ n := Nat.two_pow_pos n
      simp only [s', dif_pos h0]
      have h0' : (⟨(0 : Fin (2 ^ (n + 1))).1, h0⟩ : Fin (2 ^ n)) = 0 := rfl
      rw [h0', hs0, Set.image_empty]
    · intro t
      let t₀ : Set (Fin n) := Fin.castSucc ⁻¹' t
      rcases hs_uniq t₀ with ⟨j, hj, hj_uniq⟩
      have h_eq_pre : ∀ (A : Set (Fin n)), Fin.castSucc ⁻¹' (Fin.castSucc '' A) = A :=
        fun A => Set.preimage_image_eq A (Fin.castSucc_injective n)
      by_cases hlast : Fin.last n ∈ t
      · have ht_eq : t = insert (Fin.last n) (Fin.castSucc '' t₀) := by
          ext x
          refine Fin.lastCases ?_ (fun x' => ?_) x
          · simp [hlast]
          · simp [t₀, Fin.castSucc_ne_last]
        let i₀ : Fin (2 ^ (n + 1)) := ⟨2 ^ (n + 1) - 1 - j.1, by
          have := j.isLt
          have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
          omega⟩
        have hi₀_ge : ¬ i₀.1 < 2 ^ n := by
          have := j.isLt
          have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
          simp only [i₀]
          omega
        refine ⟨i₀, ?_, fun i hi => ?_⟩
        · simp only [s', dif_neg hi₀_ge]
          have hj_eq : ∀ h, (⟨2 ^ (n + 1) - 1 - i₀.1, h⟩ : Fin (2 ^ n)) = j := fun _ => by
            apply Fin.ext
            change 2 ^ (n + 1) - 1 - (2 ^ (n + 1) - 1 - j.1) = j.1
            have := j.isLt
            have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
            exact Nat.sub_sub_self (by omega)
          rw [hj_eq, hj, ← ht_eq]
        · by_cases hi_lt : i.1 < 2 ^ n
          · exfalso
            simp only [s', dif_pos hi_lt] at hi
            have : Fin.last n ∈ Fin.castSucc '' s ⟨i.1, hi_lt⟩ := hi ▸ hlast
            exact last_not_mem_castSucc_image _ this
          · simp only [s', dif_neg hi_lt] at hi
            have h_pre := congrArg (fun S => Fin.castSucc ⁻¹' S) hi
            have h_pre' : ∀ h, Fin.castSucc ⁻¹' (insert (Fin.last n) (Fin.castSucc '' s ⟨2 ^ (n + 1) - 1 - i.1, h⟩)) =
                s ⟨2 ^ (n + 1) - 1 - i.1, h⟩ := fun _ => by
              ext x
              simp [Fin.castSucc_ne_last]
            rw [h_pre'] at h_pre
            have h_j := hj_uniq _ h_pre
            ext
            have hj_val : 2 ^ (n + 1) - 1 - i.1 = j.1 := congrArg Fin.val h_j
            have hi_lt' := i.isLt
            have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
            simp only [i₀]
            omega
      · have ht_eq : t = Fin.castSucc '' t₀ := by
          ext x
          refine Fin.lastCases ?_ (fun x' => ?_) x
          · simp [hlast]
          · simp [t₀]
        let i₀ : Fin (2 ^ (n + 1)) := ⟨j.1, by
          have := j.isLt
          have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
          omega⟩
        have hi₀_lt : i₀.1 < 2 ^ n := j.isLt
        refine ⟨i₀, ?_, fun i hi => ?_⟩
        · simp only [s', dif_pos hi₀_lt]
          have hj_eq : (⟨i₀.1, hi₀_lt⟩ : Fin (2 ^ n)) = j := by ext; rfl
          rw [hj_eq, hj, ← ht_eq]
        · by_cases hi_lt : i.1 < 2 ^ n
          · simp only [s', dif_pos hi_lt] at hi
            have h_pre : s ⟨i.1, hi_lt⟩ = t₀ := by
              rw [← h_eq_pre (s ⟨i.1, hi_lt⟩), hi]
            have h_j := hj_uniq _ h_pre
            exact Fin.ext (by simpa [i₀] using congrArg Fin.val h_j)
          · exfalso
            simp only [s', dif_neg hi_lt] at hi
            have : Fin.last n ∈ t := by rw [← hi]; exact Set.mem_insert _ _
            exact hlast this
    · intro i hi
      have h_one_n1 : (1 : Fin (2 ^ (n + 1))).1 = 1 := by
        change 1 % 2 ^ (n + 1) = 1; exact Nat.mod_eq_of_lt (by omega)
      have h_succ_val : (i + 1).1 = i.1 + 1 := by
        rw [Fin.val_add, h_one_n1]
        exact Nat.mod_eq_of_lt hi
      have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
      by_cases h1 : i.1 + 1 < 2 ^ n
      · have hi_lt : i.1 < 2 ^ n := by omega
        have hi1_lt : (i + 1).1 < 2 ^ n := by rw [h_succ_val]; exact h1
        simp only [s', dif_pos hi_lt, dif_pos hi1_lt]
        let j : Fin (2 ^ n) := ⟨i.1, hi_lt⟩
        have hj1 : j.1 + 1 < 2 ^ n := h1
        have h_one_n : (1 : Fin (2 ^ n)).1 = 1 := by
          change 1 % 2 ^ n = 1; exact Nat.mod_eq_of_lt (by omega)
        have hj_succ : (⟨(i + 1).1, hi1_lt⟩ : Fin (2 ^ n)) = j + 1 := by
          ext
          rw [h_succ_val, Fin.val_add, h_one_n]
          exact (Nat.mod_eq_of_lt h1).symm
        rw [hj_succ, ← Set.image_symmDiff (Fin.castSucc_injective n)]
        rw [Set.ncard_image_of_injective _ (Fin.castSucc_injective n)]
        exact hs_adj j hj1
      · by_cases h2 : i.1 + 1 = 2 ^ n
        · have hi_lt : i.1 < 2 ^ n := by omega
          have hi1_ge : ¬ (i + 1).1 < 2 ^ n := by rw [h_succ_val]; omega
          simp only [s', dif_pos hi_lt, dif_neg hi1_ge]
          have h_idx : (⟨2 ^ (n + 1) - 1 - (i + 1).1, by
              have := (i + 1).isLt; omega⟩ : Fin (2 ^ n)) = ⟨i.1, hi_lt⟩ :=
            Fin.ext (by dsimp only; rw [h_succ_val]; omega)
          rw [h_idx, symmDiff_insert_of_not_mem (last_not_mem_castSucc_image _)]
          simp
        · have hi_ge : ¬ i.1 < 2 ^ n := by omega
          have hi1_ge : ¬ (i + 1).1 < 2 ^ n := by rw [h_succ_val]; omega
          simp only [s', dif_neg hi_ge, dif_neg hi1_ge]
          rw [insert_symmDiff_insert_of_not_mem (last_not_mem_castSucc_image _) (last_not_mem_castSucc_image _)]
          let j : Fin (2 ^ n) := ⟨2 ^ (n + 1) - 1 - (i + 1).1, by
            have := (i + 1).isLt; omega⟩
          have hj1 : j.1 + 1 < 2 ^ n := by
            simp only [j]; rw [h_succ_val]; omega
          have h_one_n : (1 : Fin (2 ^ n)).1 = 1 := by
            change 1 % 2 ^ n = 1; exact Nat.mod_eq_of_lt (by omega)
          have hj_succ : (⟨2 ^ (n + 1) - 1 - i.1, by
              have := i.isLt; omega⟩ : Fin (2 ^ n)) = j + 1 := by
            ext
            rw [Fin.val_add, h_one_n, Nat.mod_eq_of_lt hj1]
            dsimp only [j]
            rw [h_succ_val]
            omega
          rw [hj_succ, symmDiff_comm, ← Set.image_symmDiff (Fin.castSucc_injective n)]
          rw [Set.ncard_image_of_injective _ (Fin.castSucc_injective n)]
          exact hs_adj j hj1

/-- Unit 57: PutnamBench.putnam_1968_a3 (Putnam 1968 A3). Prove exactly this statement; do not change it. -/
theorem proof (α : Type*) [Finite α] :
    ∃ (n : ℕ) (s : Fin (2 ^ n) → Set α),
      s 0 = ∅ ∧
      (∀ t, ∃! i, s i = t) ∧
      (∀ i, i.1 + 1 < 2 ^ n → (s i ∆ s (i + 1)).ncard = 1) := by
  have := Fintype.ofFinite α
  let n := Fintype.card α
  let e : α ≃ Fin n := Fintype.equivFin α
  rcases gray_code_fin n with ⟨s, hs0, hs_uniq, hs_adj⟩
  refine ⟨n, fun i => e.symm '' (s i), ?_, ?_, ?_⟩
  · dsimp only; rw [hs0, Set.image_empty]
  · intro t
    rcases hs_uniq (e '' t) with ⟨i, hi, hi_uniq⟩
    refine ⟨i, ?_, fun j hj => hi_uniq j ?_⟩
    · dsimp only; rw [hi]
      ext x
      simp
    · dsimp only at hj; rw [← hj]
      ext x
      simp
  · intro i hi
    rw [← Set.image_symmDiff e.symm.injective, Set.ncard_image_of_injective _ e.symm.injective]
    exact hs_adj i hi

end Thsis.Unit57
