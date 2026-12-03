import Statements.PutnamBench.Putnam1977B5

open RingHom Set Nat Filter Topology
open PutnamBench

namespace Thsis.Unit114

/-- Unit 114: PutnamBench.putnam_1977_b5 (Putnam 1977 B5). Prove exactly this statement; do not change it. -/
theorem proof (n : ℕ)
(hn : n > 1)
(a : Fin n → ℝ)
(A : ℝ)
(hA : A + ∑ i : Fin n, (a i)^2 < (1/((n : ℝ) - 1))*(∑ i : Fin n, a i)^2)
: ∀ i j : Fin n, i < j → A < 2*(a i)*(a j) := by
  intro i j hij
  have hij_ne : i ≠ j := ne_of_lt hij
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    linarith
  have hA' : ((n : ℝ) - 1) * (A + ∑ k : Fin n, (a k) ^ 2) < (∑ k : Fin n, a k) ^ 2 := by
    have := mul_lt_mul_of_pos_left hA hn1_pos
    rwa [← mul_assoc, mul_one_div_cancel hn1_pos.ne', one_mul] at this
  let s' : Finset (Fin n) := (Finset.univ.erase i).erase j
  have hj_in : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij_ne.symm, Finset.mem_univ j⟩
  have hcard : s'.card = n - 2 := by
    have h1 : (Finset.univ.erase i : Finset (Fin n)).card + 1 = (Finset.univ : Finset (Fin n)).card :=
      Finset.card_erase_add_one (Finset.mem_univ i)
    have h2 : s'.card + 1 = (Finset.univ.erase i : Finset (Fin n)).card :=
      Finset.card_erase_add_one hj_in
    simp only [Finset.card_fin] at h1
    omega
  let S' : ℝ := ∑ k ∈ s', a k
  let Q' : ℝ := ∑ k ∈ s', (a k) ^ 2
  have hS_split : ∑ k : Fin n, a k = a i + a j + S' := by
    have h1 := Finset.add_sum_erase (Finset.univ : Finset (Fin n)) a (Finset.mem_univ i)
    have h2 := Finset.add_sum_erase (Finset.univ.erase i) a hj_in
    dsimp only [S', s']
    linarith
  have hQ_split : ∑ k : Fin n, (a k) ^ 2 = (a i) ^ 2 + (a j) ^ 2 + Q' := by
    have h1 := Finset.add_sum_erase (Finset.univ : Finset (Fin n)) (fun k => (a k) ^ 2) (Finset.mem_univ i)
    have h2 := Finset.add_sum_erase (Finset.univ.erase i) (fun k => (a k) ^ 2) hj_in
    dsimp only [Q', s']
    linarith
  have hbound : (∑ k : Fin n, a k) ^ 2 ≤ ((n : ℝ) - 1) * (∑ k : Fin n, (a k) ^ 2 + 2 * a i * a j) := by
    rw [hS_split, hQ_split]
    by_cases hn2 : n = 2
    · have hs'_empty : s' = ∅ := Finset.card_eq_zero.mp (by omega)
      have hS'0 : S' = 0 := by simp [S', hs'_empty]
      have hQ'0 : Q' = 0 := by simp [Q', hs'_empty]
      have hn_real : (n : ℝ) = 2 := by exact_mod_cast hn2
      rw [hS'0, hQ'0, hn_real]
      nlinarith
    · have hn_gt2 : 2 < n := by omega
      have hm_pos : (0 : ℝ) < (n : ℝ) - 2 := by
        have : (2 : ℝ) < (n : ℝ) := by exact_mod_cast hn_gt2
        linarith
      have hcs : S' ^ 2 ≤ (s'.card : ℝ) * Q' := sq_sum_le_card_mul_sum_sq
      have hcard_real : (s'.card : ℝ) = (n : ℝ) - 2 := by
        rw [hcard]
        have h2 : n - 2 + 2 = n := by omega
        have h2r : ((n - 2 : ℕ) : ℝ) + 2 = (n : ℝ) := by exact_mod_cast h2
        linarith
      rw [hcard_real] at hcs
      set m : ℝ := (n : ℝ) - 2
      set x : ℝ := a i + a j
      have hdiff : ((n : ℝ) - 1) * (a i ^ 2 + a j ^ 2 + Q' + 2 * a i * a j) - (x + S') ^ 2 =
          m * x ^ 2 + (m + 1) * Q' - 2 * x * S' - S' ^ 2 := by
        dsimp only [m, x]
        ring
      have hid : m * (m * x ^ 2 + (m + 1) * Q' - 2 * x * S' - S' ^ 2) =
          (m * x - S') ^ 2 + (m + 1) * (m * Q' - S' ^ 2) := by
        ring
      have hmul_nonneg : 0 ≤ m * (((n : ℝ) - 1) * (a i ^ 2 + a j ^ 2 + Q' + 2 * a i * a j) - (x + S') ^ 2) := by
        rw [hdiff, hid]
        have h1 : 0 ≤ (m * x - S') ^ 2 := sq_nonneg _
        have h2 : 0 ≤ (m + 1) * (m * Q' - S' ^ 2) := mul_nonneg (by linarith) (by linarith)
        linarith
      have hnonneg : 0 ≤ ((n : ℝ) - 1) * (a i ^ 2 + a j ^ 2 + Q' + 2 * a i * a j) - (x + S') ^ 2 :=
        nonneg_of_mul_nonneg_right hmul_nonneg hm_pos
      dsimp only [x] at hnonneg
      linarith
  nlinarith

end Thsis.Unit114
