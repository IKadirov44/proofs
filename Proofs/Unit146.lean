import Statements.PutnamBench.Putnam1987B2

open MvPolynomial Real Nat
open PutnamBench

namespace Thsis.Unit146

private lemma inv_choose_add_inv_choose {m r : ℕ} (hm : r + 1 ≤ m) :
    (1 : ℚ) / (choose m r : ℚ) + (1 : ℚ) / (choose m (r + 1) : ℚ) =
      ((m + 1 : ℚ) / ((m : ℚ) * (choose (m - 1) r : ℚ))) := by
  have hm_pos : 0 < m := by omega
  have hm1_eq : m - 1 + 1 = m := by omega
  have h_pos1 : (0 : ℚ) < choose m r := by exact_mod_cast Nat.choose_pos (by omega)
  have h_pos2 : (0 : ℚ) < choose m (r + 1) := by exact_mod_cast Nat.choose_pos hm
  have h_pos3 : (0 : ℚ) < choose (m - 1) r := by exact_mod_cast Nat.choose_pos (by omega)
  have h_m_pos : (0 : ℚ) < m := by exact_mod_cast hm_pos
  have h_id1 : (m - r : ℚ) * (choose m r : ℚ) = (m : ℚ) * (choose (m - 1) r : ℚ) := by
    have h_nat : (m - r) * choose m r = m * choose (m - 1) r := by
      have h_symm1 : choose m r = choose m (m - r) := (Nat.choose_symm (by omega)).symm
      have h_symm2 : choose (m - 1) r = choose (m - 1) (m - 1 - r) :=
        (Nat.choose_symm (by omega)).symm
      rw [h_symm1, h_symm2]
      have h_succ := Nat.add_one_mul_choose_eq (m - 1) (m - 1 - r)
      have h_mr : m - 1 - r + 1 = m - r := by omega
      rw [hm1_eq, h_mr] at h_succ
      linarith
    have h_q : ((m - r : ℕ) : ℚ) * (choose m r : ℚ) = (m : ℚ) * (choose (m - 1) r : ℚ) := by
      exact_mod_cast h_nat
    rwa [Nat.cast_sub (by omega)] at h_q
  have h_id2 : (r + 1 : ℚ) * (choose m (r + 1) : ℚ) = (m : ℚ) * (choose (m - 1) r : ℚ) := by
    have h_succ := Nat.add_one_mul_choose_eq (m - 1) r
    rw [hm1_eq] at h_succ
    exact_mod_cast (by linarith : (r + 1) * choose m (r + 1) = m * choose (m - 1) r)
  have h1 : (1 : ℚ) / (choose m r : ℚ) = (m - r : ℚ) / ((m : ℚ) * (choose (m - 1) r : ℚ)) := by
    rw [div_eq_div_iff h_pos1.ne' (mul_ne_zero h_m_pos.ne' h_pos3.ne')]
    linarith
  have h2 : (1 : ℚ) / (choose m (r + 1) : ℚ) = (r + 1 : ℚ) / ((m : ℚ) * (choose (m - 1) r : ℚ)) := by
    rw [div_eq_div_iff h_pos2.ne' (mul_ne_zero h_m_pos.ne' h_pos3.ne')]
    linarith
  rw [h1, h2, ← add_div]
  congr 1
  ring

/-- Unit 146: PutnamBench.putnam_1987_b2 (Putnam 1987 B2). Prove exactly this statement; do not change it. -/
theorem proof (r s t : ℕ)
(hsum : r + s ≤ t)
: (∑ i : Finset.range (s + 1), (choose s i : ℚ) / (choose t (r + i)) = ((t + 1) : ℚ) / ((t + 1 - s) * choose (t - s) r)) := by
  have h_ind : ∀ s : ℕ, ∀ r : ℕ, r + s ≤ t →
      ∑ i ∈ Finset.range (s + 1), (choose s i : ℚ) / (choose t (r + i)) =
        ((t + 1 : ℚ) / (((t : ℚ) + 1 - (s : ℚ)) * (choose (t - s) r : ℚ))) := by
    intro s
    induction s with
    | zero =>
      intro r hr
      simp only [zero_add, Finset.range_one, Finset.sum_singleton, choose_zero_right, Nat.cast_one,
                 add_zero, Nat.cast_zero, sub_zero, Nat.sub_zero]
      have ht1 : (t : ℚ) + 1 ≠ 0 := by positivity
      field_simp
    | succ s ih =>
      intro r hr
      have h_split : ∑ i ∈ Finset.range (s + 1 + 1), (choose (s + 1) i : ℚ) / (choose t (r + i)) =
          (∑ i ∈ Finset.range (s + 1), (choose s i : ℚ) / (choose t (r + i))) +
          (∑ i ∈ Finset.range (s + 1), (choose s i : ℚ) / (choose t (r + 1 + i))) := by
        rw [Finset.sum_range_succ']
        have h_mid : ∑ x ∈ Finset.range (s + 1), (choose (s + 1) (x + 1) : ℚ) / (choose t (r + (x + 1))) =
            (∑ x ∈ Finset.range (s + 1), (choose s (x + 1) : ℚ) / (choose t (r + (x + 1)))) +
            (∑ x ∈ Finset.range (s + 1), (choose s x : ℚ) / (choose t (r + 1 + x))) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [Nat.choose_succ_succ', Nat.cast_add, add_div, show r + (x + 1) = r + 1 + x by ring, add_comm]
        rw [h_mid]
        have h_zero : (choose (s + 1) 0 : ℚ) / (choose t (r + 0)) =
            (choose s 0 : ℚ) / (choose t (r + 0)) := by simp
        rw [h_zero]
        have h_top : (∑ x ∈ Finset.range (s + 1), (choose s (x + 1) : ℚ) / (choose t (r + (x + 1)))) +
            (choose s 0 : ℚ) / (choose t (r + 0)) =
            ∑ i ∈ Finset.range (s + 1), (choose s i : ℚ) / (choose t (r + i)) := by
          have h_last : choose s (s + 1) = 0 := Nat.choose_eq_zero_of_lt (Nat.lt_succ_self s)
          have h1 := Finset.sum_range_succ' (fun i => (choose s i : ℚ) / (choose t (r + i))) (s + 1)
          have h2 := Finset.sum_range_succ (fun i => (choose s i : ℚ) / (choose t (r + i))) (s + 1)
          rw [h_last, Nat.cast_zero, zero_div, add_zero] at h2
          linarith
        linarith
      rw [h_split, ih r (by omega), ih (r + 1) (by omega)]
      have h_eq1 : (t + 1 : ℚ) / (((t : ℚ) + 1 - (s : ℚ)) * (choose (t - s) r : ℚ)) +
          (t + 1 : ℚ) / (((t : ℚ) + 1 - (s : ℚ)) * (choose (t - s) (r + 1) : ℚ)) =
          ((t + 1 : ℚ) / ((t : ℚ) + 1 - (s : ℚ))) *
            ((1 : ℚ) / (choose (t - s) r : ℚ) + (1 : ℚ) / (choose (t - s) (r + 1) : ℚ)) := by
        simp only [div_eq_mul_inv, mul_inv]
        ring
      rw [h_eq1, inv_choose_add_inv_choose (by omega : r + 1 ≤ t - s)]
      have h_sub1 : ((t - s : ℕ) : ℚ) = (t : ℚ) - (s : ℚ) := by
        rw [Nat.cast_sub (by omega)]
      have h_sub2 : t - s - 1 = t - (s + 1) := by omega
      have h_ts_ne : (t : ℚ) + 1 - (s : ℚ) ≠ 0 := by
        have : (s : ℚ) ≤ (t : ℚ) := by exact_mod_cast (by omega : s ≤ t)
        linarith
      rw [h_sub1, h_sub2]
      push_cast
      field_simp
      ring
  have h_res := h_ind s r hsum
  have h_coe : ∑ i : Finset.range (s + 1), (choose s i : ℚ) / (choose t (r + i)) =
      ∑ i ∈ Finset.range (s + 1), (choose s i : ℚ) / (choose t (r + i)) :=
    Finset.sum_coe_sort (Finset.range (s + 1)) (fun i => (choose s i : ℚ) / (choose t (r + i)))
  rw [h_coe]
  exact h_res

end Thsis.Unit146
