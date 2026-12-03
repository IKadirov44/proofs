import Statements.PutnamBench.Putnam1989A6

open Nat
open PutnamBench

namespace Thsis.Unit155

private lemma card_two_props (F : Type*) [Field F] [Fintype F] (hF : Fintype.card F = 2) :
    (∀ x : F, x = 0 ∨ x = 1) ∧ (∀ x : F, x + x = 0) ∧ (∀ x : F, x ^ 2 = x) := by
  classical
  have h_univ : (Finset.univ : Finset F) = {0, 1} := by
    apply Finset.eq_of_subset_of_card_le
    · intro x _
      by_contra hx
      have h_sub : ({0, 1, x} : Finset F) ⊆ Finset.univ := Finset.subset_univ _
      have h_card3 : ({0, 1, x} : Finset F).card = 3 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        push Not at hx
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hx.2.symm]
        · simp [hx.1.symm, zero_ne_one]
      have h_le := Finset.card_le_card h_sub
      rw [Finset.card_univ, hF, h_card3] at h_le
      omega
    · rw [Finset.card_univ, hF, Finset.card_pair zero_ne_one]
  have h01 : ∀ x : F, x = 0 ∨ x = 1 := by
    intro x
    have hx : x ∈ ({0, 1} : Finset F) := by rw [← h_univ]; exact Finset.mem_univ x
    simpa using hx
  have h11 : (1 : F) + 1 = 0 := by
    rcases h01 (1 + 1) with h | h
    · exact h
    · exfalso
      have : (1 : F) = 0 := by
        have h' := congr_arg (· - (1 : F)) h
        simp at h'
      exact one_ne_zero this
  refine ⟨h01, ?_, ?_⟩
  · intro x
    rcases h01 x with rfl | rfl
    · simp
    · exact h11
  · intro x
    rcases h01 x with rfl | rfl
    · simp
    · simp

private lemma coeff_sq_char_two {F : Type*} [Field F] [Fintype F] (hF : Fintype.card F = 2)
    (f : PowerSeries F) (n : ℕ) :
    PowerSeries.coeff n (f ^ 2) = if Even n then PowerSeries.coeff (n / 2) f else 0 := by
  have h_props := card_two_props F hF
  have h_add_self : ∀ x : F, x + x = 0 := h_props.2.1
  have h_sq_self : ∀ x : F, x ^ 2 = x := h_props.2.2
  rw [sq, PowerSeries.coeff_mul]
  let S := Finset.HasAntidiagonal.antidiagonal n
  let S_lt := S.filter (fun p => p.1 < p.2)
  let S_gt := S.filter (fun p => p.2 < p.1)
  let S_eq := S.filter (fun p => p.1 = p.2)
  have h_part : S = S_lt ∪ (S_gt ∪ S_eq) := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, S_lt, S_gt, S_eq]
    constructor
    · intro hp
      rcases lt_trichotomy p.1 p.2 with h1 | h2 | h3
      · exact Or.inl ⟨hp, h1⟩
      · exact Or.inr (Or.inr ⟨hp, h2⟩)
      · exact Or.inr (Or.inl ⟨hp, h3⟩)
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
  have h_disj1 : Disjoint S_lt (S_gt ∪ S_eq) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_union, Finset.mem_filter, S_lt, S_gt, S_eq] at hp1 hp2
    rcases hp2 with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  have h_disj2 : Disjoint S_gt S_eq := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_filter, S_gt, S_eq] at hp1 hp2
    omega
  change ∑ p ∈ S, PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 f = _
  rw [h_part, Finset.sum_union h_disj1, Finset.sum_union h_disj2]
  have h_symm : ∑ p ∈ S_lt, PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 f =
      ∑ p ∈ S_gt, PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 f := by
    refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal, S, S_lt, S_gt] at hp ⊢
      exact ⟨by omega, hp.2⟩
    · intro p₁ _ p₂ _ h
      ext <;> simp_all
    · intro p hp
      refine ⟨(p.2, p.1), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal, S, S_lt, S_gt] at hp ⊢
      exact ⟨by omega, hp.2⟩
    · intro p _
      exact mul_comm _ _
  rw [← add_assoc, ← h_symm, h_add_self, zero_add]
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h_even : Even (k + k) := ⟨k, rfl⟩
    rw [if_pos h_even]
    have h_eq_sing : S_eq = {(k, k)} := by
      ext p
      simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_singleton, S, S_eq]
      constructor
      · rintro ⟨h1, h2⟩; ext <;> omega
      · rintro rfl; exact ⟨by omega, rfl⟩
    rw [h_eq_sing, Finset.sum_singleton, ← sq, h_sq_self]
    congr 2; exact (by omega : k = (k + k) / 2)
  · have h_odd : ¬Even (2 * k + 1) := by
      rintro ⟨m, hm⟩; omega
    rw [if_neg h_odd]
    have h_eq_empty : S_eq = ∅ := by
      ext p
      simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal, Finset.notMem_empty, iff_false, S, S_eq]
      rintro ⟨h1, h2⟩
      omega
    rw [h_eq_empty, Finset.sum_empty]

private def binList (n : ℕ) : List ℕ := [1] ++ digits 2 n ++ [1]

private def gapCond (L : List ℕ) : Prop :=
  ∀ i j : Fin L.length, i < j → L.get i = 1 → L.get j = 1 →
    (∀ k, i < k → k < j → L.get k = 0) → Even ((j : ℕ) - (i : ℕ) - 1)

private lemma gapCond_zero : gapCond (binList 0) := by
  have h : binList 0 = [1, 1] := by simp [binList]
  rw [h]
  intro i j hij _ _ _
  fin_cases i <;> fin_cases j <;> simp_all

private lemma gapCond_two_mul_add_one (k : ℕ) :
    gapCond (binList (2 * k + 1)) ↔ gapCond (binList k) := by
  have h_dig : digits 2 (2 * k + 1) = 1 :: digits 2 k := by
    rw [add_comm (2 * k) 1]
    exact Nat.digits_add 2 (by norm_num) 1 k (by omega) (by omega)
  have h_bin : binList (2 * k + 1) = 1 :: binList k := by
    rw [binList, h_dig]; rfl
  rw [h_bin]
  constructor
  · intro h i j hij hi hj hmid
    let i' : Fin (1 :: binList k).length := ⟨i + 1, by simp⟩
    let j' : Fin (1 :: binList k).length := ⟨j + 1, by simp⟩
    have h_res := h i' j' (by exact_mod_cast (by omega : (i : ℕ) + 1 < (j : ℕ) + 1))
      (by simpa [i'] using hi) (by simpa [j'] using hj) (fun t ht1 ht2 => by
        have ht_ge1 : 1 ≤ (t : ℕ) := by change (i : ℕ) + 1 < (t : ℕ) at ht1; omega
        have h_tlt := t.isLt
        simp only [List.length_cons] at h_tlt
        let t' : Fin (binList k).length := ⟨t - 1, by omega⟩
        have h_ilt := i.isLt
        have h_jlt := j.isLt
        have ht_mid := hmid t' (by exact_mod_cast (by change (i : ℕ) + 1 < (t : ℕ) at ht1; change (i : ℕ) < (t : ℕ) - 1; omega))
          (by exact_mod_cast (by change (t : ℕ) < (j : ℕ) + 1 at ht2; change (t : ℕ) - 1 < (j : ℕ); omega))
        have ht_eq : (1 :: binList k).get t = (binList k).get t' := by
          simp only [List.get_eq_getElem, t']
          obtain ⟨u, hu⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : (t : ℕ) ≠ 0)
          simp [hu]
        rw [ht_eq]
        exact ht_mid)
    simpa [i', j'] using h_res
  · intro h i j hij hi hj hmid
    by_cases hi0 : (i : ℕ) = 0
    · by_cases hj1 : (j : ℕ) = 1
      · rw [hi0, hj1]
        exact ⟨0, rfl⟩
      · exfalso
        have hj_gt1 : 1 < (j : ℕ) := by omega
        have h1_lt_j : (⟨1, by simp [binList]⟩ : Fin (1 :: binList k).length) < j := by
          exact_mod_cast hj_gt1
        have hi_lt_1 : i < ⟨1, by simp [binList]⟩ := by
          exact_mod_cast (by omega : (i : ℕ) < 1)
        have h_zero := hmid ⟨1, by simp [binList]⟩ hi_lt_1 h1_lt_j
        have h_one : (1 :: binList k).get ⟨1, by simp [binList]⟩ = 1 := by
          simp [binList]
        omega
    · have hi_ge1 : 1 ≤ (i : ℕ) := Nat.pos_of_ne_zero hi0
      have hj_ge1 : 1 ≤ (j : ℕ) := by omega
      have h_ilt := i.isLt
      have h_jlt := j.isLt
      simp only [List.length_cons] at h_ilt h_jlt
      let i' : Fin (binList k).length := ⟨i - 1, by omega⟩
      let j' : Fin (binList k).length := ⟨j - 1, by omega⟩
      have hi'_eq : (binList k).get i' = (1 :: binList k).get i := by
        simp only [List.get_eq_getElem, i']
        obtain ⟨u, hu⟩ := Nat.exists_eq_succ_of_ne_zero hi0
        simp [hu]
      have hj'_eq : (binList k).get j' = (1 :: binList k).get j := by
        simp only [List.get_eq_getElem, j']
        obtain ⟨u, hu⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : (j : ℕ) ≠ 0)
        simp [hu]
      have h_res := h i' j' (by exact_mod_cast (by omega : (i : ℕ) - 1 < (j : ℕ) - 1))
        (by rw [hi'_eq]; exact hi)
        (by rw [hj'_eq]; exact hj)
        (fun t ht1 ht2 => by
          let t' : Fin (1 :: binList k).length := ⟨t + 1, by simp⟩
          have h_tlt := t.isLt
          have ht_mid := hmid t' (by exact_mod_cast (by change (i : ℕ) - 1 < (t : ℕ) at ht1; change (i : ℕ) < (t : ℕ) + 1; omega))
            (by exact_mod_cast (by change (t : ℕ) < (j : ℕ) - 1 at ht2; change (t : ℕ) + 1 < (j : ℕ); omega))
          simpa [t'] using ht_mid)
      have h_eq : (j : ℕ) - (i : ℕ) - 1 = (j' : ℕ) - (i' : ℕ) - 1 := by
        dsimp [i', j']; omega
      rwa [h_eq]

private lemma not_gapCond_four_mul_add_two (m : ℕ) : ¬ gapCond (binList (4 * m + 2)) := by
  have h_dig : digits 2 (4 * m + 2) = 0 :: 1 :: digits 2 m := by
    have h1 : digits 2 (4 * m + 2) = 0 :: digits 2 (2 * m + 1) := by
      rw [show 4 * m + 2 = 0 + 2 * (2 * m + 1) by ring]
      exact Nat.digits_add 2 (by norm_num) 0 (2 * m + 1) (by omega) (by omega)
    have h2 : digits 2 (2 * m + 1) = 1 :: digits 2 m := by
      rw [add_comm (2 * m) 1]
      exact Nat.digits_add 2 (by norm_num) 1 m (by omega) (by omega)
    rw [h1, h2]
  have h_bin : binList (4 * m + 2) = 1 :: 0 :: 1 :: (digits 2 m ++ [1]) := by
    rw [binList, h_dig]; rfl
  rw [h_bin]
  intro h
  have h_len : 2 < (1 :: 0 :: 1 :: (digits 2 m ++ [1])).length := by simp
  have h_even := h ⟨0, by simp⟩ ⟨2, h_len⟩ (by exact_mod_cast (by norm_num : 0 < 2))
    rfl rfl (fun k hk1 hk2 => by
      have hk_eq : (k : ℕ) = 1 := by
        change 0 < (k : ℕ) at hk1
        change (k : ℕ) < 2 at hk2
        omega
      have hk_fin : k = ⟨1, by simp⟩ := Fin.ext hk_eq
      rw [hk_fin]
      rfl)
  simp only at h_even
  obtain ⟨r, hr⟩ := h_even
  omega

private lemma gapCond_four_mul {m : ℕ} (hm : 1 ≤ m) :
    gapCond (binList (4 * m)) ↔ gapCond (binList m) := by
  have h_dig : digits 2 (4 * m) = 0 :: 0 :: digits 2 m := by
    have h1 : digits 2 (4 * m) = 0 :: digits 2 (2 * m) := by
      rw [show 4 * m = 0 + 2 * (2 * m) by ring]
      exact Nat.digits_add 2 (by norm_num) 0 (2 * m) (by omega) (by omega)
    have h2 : digits 2 (2 * m) = 0 :: digits 2 m := by
      rw [show 2 * m = 0 + 2 * m by ring]
      exact Nat.digits_add 2 (by norm_num) 0 m (by omega) (by omega)
    rw [h1, h2]
  have h_bin : binList (4 * m) = 1 :: 0 :: 0 :: (digits 2 m ++ [1]) := by
    simp [binList, h_dig]
  have h_bin_m : binList m = 1 :: (digits 2 m ++ [1]) := by
    simp [binList]
  have h_len : (binList (4 * m)).length = (binList m).length + 2 := by
    rw [h_bin, h_bin_m]; simp
  have h_get0 : (binList (4 * m)).get ⟨0, by rw [h_bin]; simp⟩ = 1 := by simp [h_bin]
  have h_get1 : (binList (4 * m)).get ⟨1, by rw [h_bin]; simp⟩ = 0 := by simp [h_bin]
  have h_get2 : (binList (4 * m)).get ⟨2, by rw [h_bin]; simp⟩ = 0 := by simp [h_bin]
  have h_get_ge3 : ∀ (r : ℕ) (hr1 : 1 ≤ r) (hr : r + 3 ≤ (binList (4 * m)).length),
      (binList (4 * m)).get ⟨r + 2, by omega⟩ = (binList m).get ⟨r, by omega⟩ := by
    intro r hr1 hr
    obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    simp only [List.get_eq_getElem, h_bin, h_bin_m]
    rfl
  constructor
  · intro h i j hij hi hj hmid
    by_cases hi0 : (i : ℕ) = 0
    · let i' : Fin (binList (4 * m)).length := ⟨0, by rw [h_bin]; simp⟩
      let j' : Fin (binList (4 * m)).length := ⟨j + 2, by rw [h_len]; omega⟩
      have hj_ge1 : 1 ≤ (j : ℕ) := by omega
      have h_res := h i' j' (by exact_mod_cast (by omega : 0 < (j : ℕ) + 2))
        (by simp [List.get_eq_getElem, i', h_bin])
        (by
          have h_eq := h_get_ge3 j hj_ge1 (by rw [h_len]; omega)
          rw [h_eq]; exact hj)
        (fun t ht1 ht2 => by
          change 0 < (t : ℕ) at ht1
          change (t : ℕ) < (j : ℕ) + 2 at ht2
          by_cases ht1' : (t : ℕ) = 1
          · have ht_fin : t = ⟨1, by rw [h_bin]; simp⟩ := Fin.ext ht1'
            rw [ht_fin]; exact h_get1
          · by_cases ht2' : (t : ℕ) = 2
            · have ht_fin : t = ⟨2, by rw [h_bin]; simp⟩ := Fin.ext ht2'
              rw [ht_fin]; exact h_get2
            · have ht_ge3 : 3 ≤ (t : ℕ) := by omega
              let t₀ : Fin (binList m).length := ⟨t - 2, by rw [h_len] at *; omega⟩
              have ht_mid := hmid t₀ (by exact_mod_cast (by omega : (i : ℕ) < (t : ℕ) - 2))
                (by exact_mod_cast (by omega : (t : ℕ) - 2 < (j : ℕ)))
              have h_tlt := t.isLt
              have h_eq := h_get_ge3 (t - 2) (by omega) (by omega)
              have h_eq' : (binList (4 * m)).get t = (binList m).get t₀ := by
                rw [← h_eq]; congr 1; ext; dsimp; omega
              rw [h_eq']
              exact ht_mid)
      have h_even : ((j' : ℕ) - (i' : ℕ) - 1) = ((j : ℕ) - (i : ℕ) - 1) + 2 := by
        dsimp [i', j']; omega
      rw [h_even] at h_res
      obtain ⟨r, hr⟩ := h_res
      exact ⟨r - 1, by omega⟩
    · have hi_ge1 : 1 ≤ (i : ℕ) := Nat.pos_of_ne_zero hi0
      let i' : Fin (binList (4 * m)).length := ⟨i + 2, by rw [h_len]; omega⟩
      let j' : Fin (binList (4 * m)).length := ⟨j + 2, by rw [h_len]; omega⟩
      have h_res := h i' j' (by exact_mod_cast (by omega : (i : ℕ) + 2 < (j : ℕ) + 2))
        (by rw [h_get_ge3 i hi_ge1 (by rw [h_len]; omega)]; exact hi)
        (by rw [h_get_ge3 j (by omega) (by rw [h_len]; omega)]; exact hj)
        (fun t ht1 ht2 => by
          change (i : ℕ) + 2 < (t : ℕ) at ht1
          change (t : ℕ) < (j : ℕ) + 2 at ht2
          let t₀ : Fin (binList m).length := ⟨t - 2, by rw [h_len] at *; omega⟩
          have ht_mid := hmid t₀ (by exact_mod_cast (by omega : (i : ℕ) < (t : ℕ) - 2))
            (by exact_mod_cast (by omega : (t : ℕ) - 2 < (j : ℕ)))
          have h_tlt := t.isLt
          have h_eq := h_get_ge3 (t - 2) (by omega) (by omega)
          have h_eq' : (binList (4 * m)).get t = (binList m).get t₀ := by
            rw [← h_eq]; congr 1; ext; dsimp; omega
          rw [h_eq']
          exact ht_mid)
      have h_eq : (j : ℕ) - (i : ℕ) - 1 = (j' : ℕ) - (i' : ℕ) - 1 := by
        dsimp [i', j']; omega
      rwa [h_eq]
  · intro h i j hij hi hj hmid
    by_cases hi0 : (i : ℕ) = 0
    · have hj_ne1 : (j : ℕ) ≠ 1 := by
        intro h1
        have h_fin : j = ⟨1, by rw [h_bin]; simp⟩ := Fin.ext h1
        rw [h_fin, h_get1] at hj; omega
      have hj_ne2 : (j : ℕ) ≠ 2 := by
        intro h2
        have h_fin : j = ⟨2, by rw [h_bin]; simp⟩ := Fin.ext h2
        rw [h_fin, h_get2] at hj; omega
      have hj_ge3 : 3 ≤ (j : ℕ) := by omega
      let i' : Fin (binList m).length := ⟨0, by rw [h_bin_m]; simp⟩
      let j' : Fin (binList m).length := ⟨j - 2, by rw [h_len] at *; omega⟩
      have h_jlt := j.isLt
      have h_res := h i' j' (by exact_mod_cast (by omega : 0 < (j : ℕ) - 2))
        (by simp [List.get_eq_getElem, i', h_bin_m])
        (by
          have h_eq := h_get_ge3 (j - 2) (by omega) (by omega)
          have h_eq' : (binList (4 * m)).get j = (binList m).get j' := by
            rw [← h_eq]; congr 1; ext; dsimp; omega
          rw [← h_eq']; exact hj)
        (fun t ht1 ht2 => by
          change 0 < (t : ℕ) at ht1
          change (t : ℕ) < (j : ℕ) - 2 at ht2
          let t' : Fin (binList (4 * m)).length := ⟨t + 2, by rw [h_len]; omega⟩
          have ht_mid := hmid t' (by exact_mod_cast (by omega : (i : ℕ) < (t : ℕ) + 2))
            (by exact_mod_cast (by omega : (t : ℕ) + 2 < (j : ℕ)))
          have h_eq := h_get_ge3 t (by omega) (by rw [h_len]; omega)
          rw [← h_eq]
          exact ht_mid)
      have h_even : ((j : ℕ) - (i : ℕ) - 1) = ((j' : ℕ) - (i' : ℕ) - 1) + 2 := by
        dsimp [i', j']; omega
      rw [h_even]
      obtain ⟨r, hr⟩ := h_res
      exact ⟨r + 1, by omega⟩
    · have hi_ne1 : (i : ℕ) ≠ 1 := by
        intro h1
        have h_fin : i = ⟨1, by rw [h_bin]; simp⟩ := Fin.ext h1
        rw [h_fin, h_get1] at hi; omega
      have hi_ne2 : (i : ℕ) ≠ 2 := by
        intro h2
        have h_fin : i = ⟨2, by rw [h_bin]; simp⟩ := Fin.ext h2
        rw [h_fin, h_get2] at hi; omega
      have hi_ge3 : 3 ≤ (i : ℕ) := by omega
      have hj_ge3 : 3 ≤ (j : ℕ) := by omega
      let i' : Fin (binList m).length := ⟨i - 2, by rw [h_len] at *; omega⟩
      let j' : Fin (binList m).length := ⟨j - 2, by rw [h_len] at *; omega⟩
      have h_ilt := i.isLt
      have h_jlt := j.isLt
      have h_res := h i' j' (by exact_mod_cast (by omega : (i : ℕ) - 2 < (j : ℕ) - 2))
        (by
          have h_eq := h_get_ge3 (i - 2) (by omega) (by omega)
          have h_eq' : (binList (4 * m)).get i = (binList m).get i' := by
            rw [← h_eq]; congr 1; ext; dsimp; omega
          rw [← h_eq']; exact hi)
        (by
          have h_eq := h_get_ge3 (j - 2) (by omega) (by omega)
          have h_eq' : (binList (4 * m)).get j = (binList m).get j' := by
            rw [← h_eq]; congr 1; ext; dsimp; omega
          rw [← h_eq']; exact hj)
        (fun t ht1 ht2 => by
          change (i : ℕ) - 2 < (t : ℕ) at ht1
          change (t : ℕ) < (j : ℕ) - 2 at ht2
          let t' : Fin (binList (4 * m)).length := ⟨t + 2, by rw [h_len]; omega⟩
          have ht_mid := hmid t' (by exact_mod_cast (by omega : (i : ℕ) < (t : ℕ) + 2))
            (by exact_mod_cast (by omega : (t : ℕ) + 2 < (j : ℕ)))
          have h_eq := h_get_ge3 t (by omega) (by rw [h_len]; omega)
          rw [← h_eq]; exact ht_mid)
      have h_eq : (j : ℕ) - (i : ℕ) - 1 = (j' : ℕ) - (i' : ℕ) - 1 := by
        dsimp [i', j']; omega
      rwa [h_eq]

section
set_option synthInstance.maxSize 127
/-- Unit 155: PutnamBench.putnam_1989_a6 (Putnam 1989 A6). Prove exactly this statement; do not change it. -/
theorem proof (F : Type*) [Field F] [Fintype F]
(hF : Fintype.card F = 2)
(α : PowerSeries F)
(hα : ∀ n : ℕ, let bin := [1] ++ (digits 2 n) ++ [1]; PowerSeries.coeff n α = ite (∀ i j : Fin bin.length, i < j → bin.get i = 1 → bin.get j = 1 → (∀ k, i < k → k < j → bin.get k = 0) → Even ((j : ℕ) - (i : ℕ) - 1)) 1 0)
: (α ^ 3 + PowerSeries.X * α + 1 = 0) := by
  have ha_1 : ∀ n : ℕ, gapCond (binList n) → PowerSeries.coeff n α = 1 := by
    intro n hn
    have h := hα n
    dsimp at h
    rw [h]
    split_ifs with hc
    · rfl
    · exact absurd hn hc
  have ha_0 : ∀ n : ℕ, ¬gapCond (binList n) → PowerSeries.coeff n α = 0 := by
    intro n hn
    have h := hα n
    dsimp at h
    rw [h]
    split_ifs with hc
    · exact absurd hc hn
    · rfl
  have ha_iff : ∀ m n : ℕ, (gapCond (binList m) ↔ gapCond (binList n)) →
      PowerSeries.coeff m α = PowerSeries.coeff n α := by
    intro m n hiff
    by_cases hm : gapCond (binList m)
    · rw [ha_1 m hm, ha_1 n (hiff.mp hm)]
    · rw [ha_0 m hm, ha_0 n (fun hn => hm (hiff.mpr hn))]
  have ha0 : PowerSeries.coeff 0 α = 1 := ha_1 0 gapCond_zero
  have ha_odd : ∀ k : ℕ, PowerSeries.coeff (2 * k + 1) α = PowerSeries.coeff k α :=
    fun k => ha_iff (2 * k + 1) k (gapCond_two_mul_add_one k)
  have ha_4m2 : ∀ m : ℕ, PowerSeries.coeff (4 * m + 2) α = 0 :=
    fun m => ha_0 (4 * m + 2) (not_gapCond_four_mul_add_two m)
  have ha_4m : ∀ m : ℕ, 1 ≤ m → PowerSeries.coeff (4 * m) α = PowerSeries.coeff m α :=
    fun m hm => ha_iff (4 * m) m (gapCond_four_mul hm)
  have h_add_self : ∀ x : F, x + x = 0 := (card_two_props F hF).2.1
  have h_alpha_eq : α = α ^ 4 + PowerSeries.X * α ^ 2 := by
    ext n
    rw [map_add]
    have h4 : PowerSeries.coeff n (α ^ 4) = PowerSeries.coeff n ((α ^ 2) ^ 2) := by
      congr 1; ring
    rw [h4, coeff_sq_char_two hF (α ^ 2) n]
    have h_cases : n = 0 ∨ (∃ m ≥ 1, n = 4 * m) ∨ (∃ m, n = 4 * m + 2) ∨ (∃ k, n = 2 * k + 1) := by
      rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · by_cases hm : m = 0
          · left; omega
          · right; left; exact ⟨m, by omega, by omega⟩
        · right; right; left; exact ⟨m, by omega⟩
      · right; right; right; exact ⟨k, rfl⟩
    rcases h_cases with rfl | ⟨m, hm, rfl⟩ | ⟨m, rfl⟩ | ⟨k, rfl⟩
    · rw [PowerSeries.coeff_zero_X_mul, add_zero, if_pos (by exact ⟨0, rfl⟩),
          show (0 : ℕ) / 2 = 0 by rfl, coeff_sq_char_two hF α 0, if_pos (by exact ⟨0, rfl⟩),
          show (0 : ℕ) / 2 = 0 by rfl]
    · have h_even1 : Even (4 * m) := ⟨2 * m, by ring⟩
      have h_even2 : Even (4 * m / 2) := ⟨m, by omega⟩
      have h_odd_pred : ¬Even (4 * m - 1) := by rintro ⟨r, hr⟩; omega
      rw [if_pos h_even1, coeff_sq_char_two hF α (4 * m / 2), if_pos h_even2]
      rw [show 4 * m = (4 * m - 1) + 1 by omega, PowerSeries.coeff_succ_X_mul,
          coeff_sq_char_two hF α (4 * m - 1), if_neg h_odd_pred, add_zero,
          show (4 * m - 1 + 1) / 2 / 2 = m by omega,
          show 4 * m - 1 + 1 = 4 * m by omega, ha_4m m hm]
    · have h_even1 : Even (4 * m + 2) := ⟨2 * m + 1, by ring⟩
      have h_odd2 : ¬Even ((4 * m + 2) / 2) := by
        rw [show (4 * m + 2) / 2 = 2 * m + 1 by omega]
        rintro ⟨r, hr⟩; omega
      have h_odd_pred : ¬Even (4 * m + 1) := by rintro ⟨r, hr⟩; omega
      rw [if_pos h_even1, coeff_sq_char_two hF α ((4 * m + 2) / 2), if_neg h_odd2,
          show 4 * m + 2 = (4 * m + 1) + 1 by ring, PowerSeries.coeff_succ_X_mul,
          coeff_sq_char_two hF α (4 * m + 1), if_neg h_odd_pred, add_zero, ha_4m2 m]
    · have h_odd1 : ¬Even (2 * k + 1) := by rintro ⟨r, hr⟩; omega
      rw [if_neg h_odd1, zero_add, PowerSeries.coeff_succ_X_mul,
          coeff_sq_char_two hF α (2 * k), if_pos ⟨k, by ring⟩, show 2 * k / 2 = k by omega, ha_odd k]
  have h_prod : α * (α ^ 3 + PowerSeries.X * α + 1) = 0 := by
    calc α * (α ^ 3 + PowerSeries.X * α + 1)
        = (α ^ 4 + PowerSeries.X * α ^ 2) + α := by ring
      _ = α + α := by rw [← h_alpha_eq]
      _ = 0 := by
          ext n
          simp only [map_add, map_zero]
          exact h_add_self _
  have hα_ne : α ≠ 0 := by
    intro h
    rw [h, map_zero] at ha0
    exact zero_ne_one ha0
  exact (mul_eq_zero.mp h_prod).resolve_left hα_ne

end

end Thsis.Unit155
