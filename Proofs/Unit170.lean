import Statements.PutnamBench.Putnam1993A6

open PutnamBench

namespace Thsis.Unit170

private lemma sqrt3_gt_one : 1 < Real.sqrt 3 := by
  rw [← Real.sqrt_one]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma sqrt3_lt_two : Real.sqrt 3 < 2 := by
  rw [show (2 : ℝ) = Real.sqrt 4 by norm_num]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma irrational_sqrt3 : Irrational (Real.sqrt 3) :=
  Nat.Prime.irrational_sqrt (by norm_num : Nat.Prime 3)

private lemma floor_neg_of_not_int {x : ℝ} (hx : ∀ k : ℤ, x ≠ k) :
    Int.floor (-x) = -Int.floor x - 1 := by
  have hlt : (Int.floor x : ℝ) < x :=
    lt_of_le_of_ne (Int.floor_le x) (fun h => hx (Int.floor x) h.symm)
  have hgt : -x < (-Int.floor x - 1 : ℤ) + 1 := by
    push_cast; linarith
  have hle : ((-Int.floor x - 1 : ℤ) : ℝ) ≤ -x := by
    have := Int.lt_floor_add_one x
    push_cast; linarith
  exact Int.floor_eq_iff.mpr ⟨hle, hgt⟩

/-- Unit 170: PutnamBench.putnam_1993_a6 (Putnam 1993 A6). Prove exactly this statement; do not change it. -/
theorem proof (seq : ℕ → ℤ)
(hseq23 : ∀ n, seq n = 2 ∨ seq n = 3)
(hseq2inds : ∀ n, seq n = 2 ↔ (∃ N : ℕ, n = ∑ i : Fin N, (seq i + 1)))
: ∃ r : ℝ, ∀ n, seq n = 2 ↔ (∃ m : ℤ, n + 1 = 1 + Int.floor (r * m)) := by
  let r : ℝ := 2 + Real.sqrt 3
  have hr_gt3 : 3 < r := by linarith [sqrt3_gt_one]
  have hr_lt4 : r < 4 := by linarith [sqrt3_lt_two]
  have hr_inv : r⁻¹ = 2 - Real.sqrt 3 := by
    have h1 : (2 + Real.sqrt 3) * (2 - Real.sqrt 3) = 1 := by
      have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
      linarith
    exact inv_eq_of_mul_eq_one_right h1
  let s : ℕ → ℤ := fun N => ∑ i : Fin N, (seq i + 1)
  have hs_succ : ∀ N, s (N + 1) = s N + (seq N + 1) := by
    intro N
    simp only [s, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]
  have hs_ge : ∀ N : ℕ, 3 * (N : ℤ) ≤ s N := by
    intro N
    induction N with
    | zero => simp [s]
    | succ N ih =>
      rw [hs_succ]
      rcases hseq23 N with h | h <;> omega
  have hs_strictMono : StrictMono s := by
    apply strictMono_nat_of_lt_succ
    intro N
    rw [hs_succ]
    rcases hseq23 N with h | h <;> omega
  have hs_eq : ∀ N : ℕ, s N = Int.floor (r * N) := by
    intro N
    induction N using Nat.strong_induction_on with
    | h N ih =>
      rcases Nat.eq_zero_or_pos N with rfl | hN_pos
      · simp [s]
      · have h_sum_split : s N = 4 * (N : ℤ) -
            ((Finset.univ.filter (fun i : Fin N => seq i = 2)).card : ℤ) := by
          have h_each : ∀ i : Fin N, seq i + 1 = 4 - if seq i = 2 then 1 else 0 := by
            intro i
            rcases hseq23 i with h | h <;> simp [h]
          have h_sum : s N = ∑ i : Fin N, (4 - if seq i = 2 then (1 : ℤ) else 0) :=
            Finset.sum_congr rfl fun i _ => h_each i
          rw [h_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, mul_comm (N : ℤ) 4, ← Finset.sum_filter]
          simp
        have h_bij : ∀ i : Fin N, seq i = 2 ↔
            ∃ K : ℕ, K < N ∧ (i : ℤ) = Int.floor (r * K) := by
          intro i
          rw [hseq2inds]
          constructor
          · rintro ⟨K, hK⟩
            change (i : ℤ) = s K at hK
            have h3K : 3 * (K : ℤ) < N := by
              have := hs_ge K
              omega
            have hKN : K < N := by omega
            exact ⟨K, hKN, by rw [← ih K hKN]; exact hK⟩
          · rintro ⟨K, hKN, hK⟩
            refine ⟨K, ?_⟩
            change (i : ℤ) = s K
            rw [ih K hKN]; exact hK
        have h_irr : ∀ k : ℤ, (N : ℝ) * Real.sqrt 3 ≠ k := by
          intro k
          have h_irr_prod : Irrational ((N : ℝ) * Real.sqrt 3) :=
            irrational_sqrt3.natCast_mul (by omega)
          exact h_irr_prod.ne_int k
        let M : ℤ := Int.floor ((N : ℝ) * (2 - Real.sqrt 3))
        have hM_nonneg : 0 ≤ M := by
          apply Int.floor_nonneg.mpr
          have h2 : 0 < 2 - Real.sqrt 3 := by linarith [sqrt3_lt_two]
          positivity
        let M_nat : ℕ := M.toNat
        have hM_eq : (M_nat : ℤ) = M := Int.toNat_of_nonneg hM_nonneg
        have h_floor_rel : ∀ K : ℕ, (Int.floor (r * K) < (N : ℤ)) ↔ K ≤ M_nat := by
          intro K
          rw [Int.floor_lt]
          push_cast
          have h_equiv : r * (K : ℝ) < N ↔ (K : ℝ) < (N : ℝ) * (2 - Real.sqrt 3) := by
            rw [← hr_inv]
            constructor
            · intro h
              calc (K : ℝ) = r⁻¹ * (r * K) := by rw [← mul_assoc, inv_mul_cancel₀ (by linarith), one_mul]
                _ < r⁻¹ * N := mul_lt_mul_of_pos_left h (by positivity)
                _ = N * r⁻¹ := mul_comm _ _
            · intro h
              calc r * (K : ℝ) < r * (N * r⁻¹) := mul_lt_mul_of_pos_left h (by linarith)
                _ = N := by rw [mul_comm (N : ℝ) r⁻¹, ← mul_assoc, mul_inv_cancel₀ (by linarith), one_mul]
          rw [h_equiv]
          constructor
          · intro hK
            have h_fl : (K : ℤ) ≤ M := Int.le_floor.mpr (le_of_lt hK)
            omega
          · intro hK
            have hK_le_M : (K : ℝ) ≤ M := by exact_mod_cast (by omega : (K : ℤ) ≤ M)
            have hM_lt : (M : ℝ) < (N : ℝ) * (2 - Real.sqrt 3) := by
              refine lt_of_le_of_ne (Int.floor_le _) ?_
              intro h_eq
              have h_int : (N : ℝ) * Real.sqrt 3 = (2 * (N : ℤ) - M : ℤ) := by
                push_cast; linarith
              exact h_irr (2 * (N : ℤ) - M) h_int
            linarith
        have h_card_eq : (Finset.univ.filter (fun i : Fin N => seq i = 2)).card = M_nat + 1 := by
          symm
          rw [← Finset.card_range (M_nat + 1)]
          refine Finset.card_bij
            (fun K hK => ⟨(Int.floor (r * K)).toNat, by
              have hK_le : K ≤ M_nat := Nat.lt_succ_iff.mp (Finset.mem_range.mp hK)
              have hK_lt : Int.floor (r * K) < N := (h_floor_rel K).mpr hK_le
              have hK_nn : 0 ≤ Int.floor (r * K) := Int.floor_nonneg.mpr (by positivity)
              omega⟩)
            ?_ ?_ ?_
          · intro K hK
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            have hK_le : K ≤ M_nat := Nat.lt_succ_iff.mp (Finset.mem_range.mp hK)
            have hK_lt : Int.floor (r * K) < N := (h_floor_rel K).mpr hK_le
            have hK_nn : 0 ≤ Int.floor (r * K) := Int.floor_nonneg.mpr (by positivity)
            have hrK_lt : r * (K : ℝ) < N := Int.floor_lt.mp hK_lt
            have hK_lt_N : K < N := by
              have h3 : (3 : ℝ) * K ≤ r * K := by nlinarith
              have : (3 : ℝ) * K < N := by linarith
              have : (K : ℝ) < N := by linarith
              exact_mod_cast this
            have h_fin := h_bij ⟨(Int.floor (r * K)).toNat, by omega⟩
            dsimp at h_fin
            rw [h_fin]
            exact ⟨K, hK_lt_N, Int.toNat_of_nonneg hK_nn⟩
          · intro K₁ hK₁ K₂ hK₂ h_eq
            have h_val := congr_arg Fin.val h_eq
            dsimp at h_val
            have h1_nn : 0 ≤ Int.floor (r * K₁) := Int.floor_nonneg.mpr (by positivity)
            have h2_nn : 0 ≤ Int.floor (r * K₂) := Int.floor_nonneg.mpr (by positivity)
            have h_fl_eq : Int.floor (r * K₁) = Int.floor (r * K₂) := by omega
            by_contra hne
            wlog hlt : K₁ < K₂ generalizing K₁ K₂
            · exact this K₂ hK₂ K₁ hK₁ h_eq.symm h_val.symm h2_nn h1_nn h_fl_eq.symm (Ne.symm hne) (by omega)
            have h_step : r * (K₁ : ℝ) + 1 < r * (K₂ : ℝ) := by
              have : (K₁ : ℝ) + 1 ≤ K₂ := by exact_mod_cast hlt
              nlinarith
            have h_lt_fl : Int.floor (r * K₁) < Int.floor (r * K₂) := by
              have h1 : (Int.floor (r * K₁) : ℝ) ≤ r * K₁ := Int.floor_le _
              have h2 : (Int.floor (r * K₁) + 1 : ℤ) ≤ Int.floor (r * K₂) := by
                rw [Int.le_floor]; push_cast; linarith
              omega
            omega
          · intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            rw [h_bij] at hi
            rcases hi with ⟨K, _, hK⟩
            have hK_lt : Int.floor (r * K) < N := by
              rw [← hK]
              exact_mod_cast i.isLt
            have hK_le : K ≤ M_nat := (h_floor_rel K).mp hK_lt
            refine ⟨K, Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hK_le), ?_⟩
            ext
            dsimp
            omega
        have hM_formula : M + 1 = 2 * (N : ℤ) - Int.floor ((N : ℝ) * Real.sqrt 3) := by
          have h_split : (N : ℝ) * (2 - Real.sqrt 3) = (2 * (N : ℤ) : ℤ) + (-(N * Real.sqrt 3)) := by
            push_cast; ring
          have h_fl : Int.floor ((N : ℝ) * (2 - Real.sqrt 3)) =
              (2 * (N : ℤ) : ℤ) + Int.floor (-(N * Real.sqrt 3)) := by
            rw [h_split, Int.floor_intCast_add]
          rw [show M = Int.floor ((N : ℝ) * (2 - Real.sqrt 3)) from rfl, h_fl,
              floor_neg_of_not_int h_irr]
          ring
        have hrN_formula : Int.floor (r * N) = 2 * (N : ℤ) + Int.floor ((N : ℝ) * Real.sqrt 3) := by
          have h_split : r * (N : ℝ) = ((2 * (N : ℤ) : ℤ) : ℝ) + (N : ℝ) * Real.sqrt 3 := by
            dsimp [r]; push_cast; ring
          rw [h_split, Int.floor_intCast_add]
        omega
  refine ⟨r, fun n => ?_⟩
  rw [hseq2inds]
  constructor
  · rintro ⟨N, hN⟩
    refine ⟨N, ?_⟩
    change (n : ℤ) = s N at hN
    simp only [Int.cast_natCast]
    rw [← hs_eq N]
    omega
  · rintro ⟨m, hm⟩
    have hm_nonneg : 0 ≤ m := by
      by_contra h_neg
      push Not at h_neg
      have hm_lt : (m : ℝ) ≤ -1 := by exact_mod_cast (by omega : m ≤ -1)
      have h_fl_neg : Int.floor (r * m) < 0 := by
        rw [Int.floor_lt]
        have : r * (m : ℝ) ≤ -r := by nlinarith
        push_cast
        linarith
      omega
    refine ⟨m.toNat, ?_⟩
    have hm_eq : (m.toNat : ℤ) = m := Int.toNat_of_nonneg hm_nonneg
    have h_eq : (n : ℤ) = s m.toNat := by
      rw [hs_eq m.toNat, show (m.toNat : ℝ) = (m : ℝ) from by exact_mod_cast hm_eq]
      omega
    exact h_eq

end Thsis.Unit170
