import Statements.PutnamBench.Putnam1971B6

open Set MvPolynomial
open PutnamBench

namespace Thsis.Unit85

private lemma delta_odd {δ : ℤ → ℤ} (hδ : δ = fun n => sSup {t | Odd t ∧ t ∣ n})
    {n : ℤ} (hn : 0 < n) (hodd : Odd n) : δ n = n := by
  rw [hδ]
  have hbdd : BddAbove {t : ℤ | Odd t ∧ t ∣ n} := ⟨n, fun t ht => Int.le_of_dvd hn ht.2⟩
  have hmem : n ∈ {t : ℤ | Odd t ∧ t ∣ n} := ⟨hodd, dvd_rfl⟩
  exact le_antisymm (csSup_le ⟨n, hmem⟩ fun t ht => Int.le_of_dvd hn ht.2) (le_csSup hbdd hmem)

private lemma delta_two_mul {δ : ℤ → ℤ} (hδ : δ = fun n => sSup {t | Odd t ∧ t ∣ n})
    (m : ℤ) : δ (2 * m) = δ m := by
  rw [hδ]
  apply congr_arg sSup
  ext t
  constructor
  · rintro ⟨ht, hdiv⟩
    refine ⟨ht, ?_⟩
    rcases hdiv with ⟨q, hq⟩
    have hq_even : Even q := by
      by_contra hq_odd
      rw [Int.not_even_iff_odd] at hq_odd
      have hprod_odd : Odd (t * q) := ht.mul hq_odd
      rw [← hq] at hprod_odd
      exact (Int.not_odd_iff_even.mpr (even_two_mul m)) hprod_odd
    rcases hq_even with ⟨q', rfl⟩
    exact ⟨q', by linarith⟩
  · rintro ⟨ht, hdiv⟩
    exact ⟨ht, dvd_mul_of_dvd_right hdiv 2⟩

private lemma sum_Icc_int_eq_range (g : ℤ → ℚ) (n : ℕ) :
    ∑ i ∈ Finset.Icc (1 : ℤ) (n : ℤ), g i = ∑ i ∈ Finset.range n, g ((i : ℤ) + 1) := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    have h1 : Finset.Icc (1 : ℤ) ((n + 1 : ℕ) : ℤ) =
        insert ((n + 1 : ℕ) : ℤ) (Finset.Icc (1 : ℤ) (n : ℤ)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hmem : ((n + 1 : ℕ) : ℤ) ∉ Finset.Icc (1 : ℤ) (n : ℤ) := by
      simp only [Finset.mem_Icc]
      omega
    rw [h1, Finset.sum_insert hmem, ih, Finset.sum_range_succ]
    push_cast
    ring

private lemma sum_range_two_mul (h : ℕ → ℚ) (k : ℕ) :
    ∑ i ∈ Finset.range (2 * k), h i = ∑ j ∈ Finset.range k, (h (2 * j) + h (2 * j + 1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ]
    ring

/-- Unit 85: PutnamBench.putnam_1971_b6 (Putnam 1971 B6). Prove exactly this statement; do not change it. -/
theorem proof (δ : ℤ → ℤ)
(hδ : δ = fun n => sSup {t | Odd t ∧ t ∣ n})
: ∀ x : ℤ, x > 0 → |∑ i ∈ Finset.Icc 1 x, (δ i)/(i : ℚ) - 2*x/3| < 1 := by
  let g : ℤ → ℚ := fun i => (δ i : ℚ) / (i : ℚ)
  let S : ℕ → ℚ := fun n => ∑ i ∈ Finset.Icc (1 : ℤ) (n : ℤ), g i
  have hg_odd : ∀ j : ℕ, g (2 * (j : ℤ) + 1) = 1 := by
    intro j
    dsimp [g]
    have hodd : Odd (2 * (j : ℤ) + 1) := ⟨j, rfl⟩
    rw [delta_odd hδ (by omega) hodd, div_self (by positivity)]
  have hg_even : ∀ j : ℕ, g (2 * ((j : ℤ) + 1)) = g ((j : ℤ) + 1) / 2 := by
    intro j
    dsimp [g]
    rw [delta_two_mul hδ]
    push_cast
    field_simp
  have hS_even : ∀ k : ℕ, S (2 * k) = (k : ℚ) + S k / 2 := by
    intro k
    dsimp [S]
    rw [show (2 * (k : ℤ)) = ((2 * k : ℕ) : ℤ) by push_cast; rfl]
    rw [sum_Icc_int_eq_range g (2 * k), sum_range_two_mul, sum_Icc_int_eq_range g k]
    have hterm : ∀ j : ℕ, g (((2 * j : ℕ) : ℤ) + 1) + g (((2 * j + 1 : ℕ) : ℤ) + 1) =
        1 + g ((j : ℤ) + 1) / 2 := by
      intro j
      have h1 : (((2 * j : ℕ) : ℤ) + 1) = 2 * (j : ℤ) + 1 := by push_cast; ring
      have h2 : (((2 * j + 1 : ℕ) : ℤ) + 1) = 2 * ((j : ℤ) + 1) := by push_cast; ring
      rw [h1, h2, hg_odd j, hg_even j]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one, ← Finset.sum_div]
  have hS_odd : ∀ k : ℕ, S (2 * k + 1) = (k : ℚ) + 1 + S k / 2 := by
    intro k
    have h1 : S (2 * k + 1) = S (2 * k) + g ((2 * k : ℤ) + 1) := by
      dsimp [S]
      rw [show (2 * (k : ℤ) + 1) = ((2 * k + 1 : ℕ) : ℤ) by push_cast; rfl]
      rw [show (2 * (k : ℤ)) = ((2 * k : ℕ) : ℤ) by push_cast; rfl]
      rw [sum_Icc_int_eq_range g (2 * k + 1), Finset.sum_range_succ, ← sum_Icc_int_eq_range g (2 * k)]
      push_cast
      rfl
    rw [h1, hS_even k, hg_odd k]
    ring
  have hD_bound : ∀ n : ℕ, 0 ≤ S n - 2 * (n : ℚ) / 3 ∧ S n - 2 * (n : ℚ) / 3 < 2 / 3 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
      · cases k with
        | zero =>
          simp [S]
        | succ k =>
          have hlt : k + 1 < 2 * (k + 1) := by omega
          obtain ⟨hlo, hhi⟩ := ih (k + 1) hlt
          rw [hS_even (k + 1)]
          push_cast at *
          constructor <;> linarith
      · have hlt : k < 2 * k + 1 := by omega
        obtain ⟨hlo, hhi⟩ := ih k hlt
        rw [hS_odd k]
        push_cast at *
        constructor <;> linarith
  intro x hx
  lift x to ℕ using hx.le
  obtain ⟨hlo, hhi⟩ := hD_bound x
  change |S x - 2 * (x : ℚ) / 3| < 1
  rw [abs_lt]
  constructor <;> linarith

end Thsis.Unit85
