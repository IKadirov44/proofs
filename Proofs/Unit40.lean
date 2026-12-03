import Statements.PutnamBench.Putnam1966B2

open PutnamBench

namespace Thsis.Unit40

/-- Unit 40: PutnamBench.putnam_1966_b2 (Putnam 1966 B2). Prove exactly this statement; do not change it. -/
theorem proof (S : ℤ → Set ℤ)
(hS : S = fun n : ℤ => {n, n + 1, n + 2, n + 3, n + 4, n + 5, n + 6, n + 7, n + 8, n + 9})
: ∀ n : ℤ, n > 0 → (∃ k ∈ S n, ∀ m ∈ S n, k ≠ m → IsCoprime m k) := by
  have h_fin6 : ∀ r : Fin 6, ∃ i1 i2 i3 : Fin 10,
      i1 < i2 ∧ i2 < i3 ∧
      ((r : ℕ) + i1) % 2 ≠ 0 ∧ ((r : ℕ) + i1) % 3 ≠ 0 ∧
      ((r : ℕ) + i2) % 2 ≠ 0 ∧ ((r : ℕ) + i2) % 3 ≠ 0 ∧
      ((r : ℕ) + i3) % 2 ≠ 0 ∧ ((r : ℕ) + i3) % 3 ≠ 0 := by decide
  intro n hn
  let r : Fin 6 := ⟨(n % 6).toNat, by omega⟩
  obtain ⟨i1, i2, i3, h12, h23, h1_2, h1_3, h2_2, h2_3, h3_2, h3_3⟩ := h_fin6 r
  have h_mod6 : ∀ (i : Fin 10), ((r : ℕ) + i) % 2 ≠ 0 → ((r : ℕ) + i) % 3 ≠ 0 →
      (n + (i : ℕ)) % 2 ≠ 0 ∧ (n + (i : ℕ)) % 3 ≠ 0 := by
    intro i h2 h3
    constructor
    · have : ((n + (i : ℕ)) % 2 : ℤ) = (((r : ℕ) + i : ℕ) % 2 : ℕ) := by dsimp only [r]; omega
      rw [this]; exact_mod_cast h2
    · have : ((n + (i : ℕ)) % 3 : ℤ) = (((r : ℕ) + i : ℕ) % 3 : ℕ) := by dsimp only [r]; omega
      rw [this]; exact_mod_cast h3
  have h_not_two_div : ∀ (p : ℤ) (a b : Fin 10), p = 5 ∨ p = 7 →
      a < b → (n + (a : ℕ)) % 2 ≠ 0 → (n + (b : ℕ)) % 2 ≠ 0 →
      (n + (a : ℕ)) % p = 0 → (n + (b : ℕ)) % p = 0 → False := by
    intro p a b hp hab ha2 hb2 hap hbp
    have h_diff_dvd : p ∣ ((n + (b : ℕ)) - (n + (a : ℕ))) := by
      have ha_dvd : p ∣ (n + (a : ℕ)) := Int.dvd_of_emod_eq_zero hap
      have hb_dvd : p ∣ (n + (b : ℕ)) := Int.dvd_of_emod_eq_zero hbp
      exact dvd_sub hb_dvd ha_dvd
    have h_even_diff : ((n + (b : ℕ)) - (n + (a : ℕ))) % 2 = 0 := by omega
    have h_ab_lt : (a : ℤ) < (b : ℤ) := by exact_mod_cast hab
    have hb10 : (b : ℤ) < 10 := by exact_mod_cast b.isLt
    have ha0 : 0 ≤ (a : ℤ) := by omega
    rcases hp with rfl | rfl
    · have : (b : ℤ) - (a : ℤ) = 5 := by
        have : (5 : ℤ) ∣ ((b : ℤ) - (a : ℤ)) := by simpa using h_diff_dvd
        rcases this with ⟨t, ht⟩
        omega
      omega
    · have : (b : ℤ) - (a : ℤ) = 7 := by
        have : (7 : ℤ) ∣ ((b : ℤ) - (a : ℤ)) := by simpa using h_diff_dvd
        rcases this with ⟨t, ht⟩
        omega
      omega
  obtain ⟨h1_2', h1_3'⟩ := h_mod6 i1 h1_2 h1_3
  obtain ⟨h2_2', h2_3'⟩ := h_mod6 i2 h2_2 h2_3
  obtain ⟨h3_2', h3_3'⟩ := h_mod6 i3 h3_2 h3_3
  have h_exists_good : ∃ i : Fin 10,
      (n + (i : ℕ)) % 2 ≠ 0 ∧ (n + (i : ℕ)) % 3 ≠ 0 ∧
      (n + (i : ℕ)) % 5 ≠ 0 ∧ (n + (i : ℕ)) % 7 ≠ 0 := by
    by_cases h15 : (n + (i1 : ℕ)) % 5 = 0
    · have h25 : (n + (i2 : ℕ)) % 5 ≠ 0 := fun h => h_not_two_div 5 i1 i2 (Or.inl rfl) h12 h1_2' h2_2' h15 h
      have h35 : (n + (i3 : ℕ)) % 5 ≠ 0 := fun h => h_not_two_div 5 i1 i3 (Or.inl rfl) (h12.trans h23) h1_2' h3_2' h15 h
      by_cases h27 : (n + (i2 : ℕ)) % 7 = 0
      · have h37 : (n + (i3 : ℕ)) % 7 ≠ 0 := fun h => h_not_two_div 7 i2 i3 (Or.inr rfl) h23 h2_2' h3_2' h27 h
        exact ⟨i3, h3_2', h3_3', h35, h37⟩
      · exact ⟨i2, h2_2', h2_3', h25, h27⟩
    · by_cases h17 : (n + (i1 : ℕ)) % 7 = 0
      · have h27 : (n + (i2 : ℕ)) % 7 ≠ 0 := fun h => h_not_two_div 7 i1 i2 (Or.inr rfl) h12 h1_2' h2_2' h17 h
        have h37 : (n + (i3 : ℕ)) % 7 ≠ 0 := fun h => h_not_two_div 7 i1 i3 (Or.inr rfl) (h12.trans h23) h1_2' h3_2' h17 h
        by_cases h25 : (n + (i2 : ℕ)) % 5 = 0
        · have h35 : (n + (i3 : ℕ)) % 5 ≠ 0 := fun h => h_not_two_div 5 i2 i3 (Or.inl rfl) h23 h2_2' h3_2' h25 h
          exact ⟨i3, h3_2', h3_3', h35, h37⟩
        · exact ⟨i2, h2_2', h2_3', h25, h27⟩
      · exact ⟨i1, h1_2', h1_3', h15, h17⟩
  obtain ⟨i, hk2, hk3, hk5, hk7⟩ := h_exists_good
  let k : ℤ := n + (i : ℕ)
  have hk_mem : k ∈ S n := by
    rw [hS]
    fin_cases i <;> simp [k]
  refine ⟨k, hk_mem, fun m hm hkm => ?_⟩
  have hm_range : ∃ j : Fin 10, m = n + (j : ℕ) := by
    rw [hS] at hm
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · exact ⟨2, by simp⟩
    · exact ⟨3, by simp⟩
    · exact ⟨4, by simp⟩
    · exact ⟨5, by simp⟩
    · exact ⟨6, by simp⟩
    · exact ⟨7, by simp⟩
    · exact ⟨8, by simp⟩
    · exact ⟨9, by simp⟩
  rcases hm_range with ⟨j, rfl⟩
  have h_cop_prime : ∀ p : ℕ, Nat.Prime p → k % (p : ℤ) ≠ 0 → IsCoprime (p : ℤ) k := by
    intro p hp hmod
    have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    refine hp_int.coprime_iff_not_dvd.mpr ?_
    rwa [Int.dvd_iff_emod_eq_zero]
  have hc2 : IsCoprime (2 : ℤ) k := h_cop_prime 2 (by decide) hk2
  have hc3 : IsCoprime (3 : ℤ) k := h_cop_prime 3 (by decide) hk3
  have hc5 : IsCoprime (5 : ℤ) k := h_cop_prime 5 (by decide) hk5
  have hc7 : IsCoprime (7 : ℤ) k := h_cop_prime 7 (by decide) hk7
  have hc2520 : IsCoprime (2520 : ℤ) k := by
    have h23 : (2520 : ℤ) = 2 ^ 3 * 3 ^ 2 * 5 * 7 := by norm_num
    rw [h23]
    exact (((hc2.pow_left).mul_left (hc3.pow_left)).mul_left hc5).mul_left hc7
  have hd_dvd : (n + (j : ℕ) - k) ∣ (2520 : ℤ) := by
    have hj_lt : (j : ℕ) < 10 := j.isLt
    have hi_lt : (i : ℕ) < 10 := i.isLt
    have hd_range : (n + (j : ℕ) - k) = -9 ∨ (n + (j : ℕ) - k) = -8 ∨ (n + (j : ℕ) - k) = -7 ∨
        (n + (j : ℕ) - k) = -6 ∨ (n + (j : ℕ) - k) = -5 ∨ (n + (j : ℕ) - k) = -4 ∨
        (n + (j : ℕ) - k) = -3 ∨ (n + (j : ℕ) - k) = -2 ∨ (n + (j : ℕ) - k) = -1 ∨
        (n + (j : ℕ) - k) = 1 ∨ (n + (j : ℕ) - k) = 2 ∨ (n + (j : ℕ) - k) = 3 ∨
        (n + (j : ℕ) - k) = 4 ∨ (n + (j : ℕ) - k) = 5 ∨ (n + (j : ℕ) - k) = 6 ∨
        (n + (j : ℕ) - k) = 7 ∨ (n + (j : ℕ) - k) = 8 ∨ (n + (j : ℕ) - k) = 9 := by
      dsimp only [k] at *
      omega
    rcases hd_range with h | h | h | h | h | h | h | h | h |
        h | h | h | h | h | h | h | h | h <;> rw [h] <;> norm_num
  rcases hc2520 with ⟨a, b, hab⟩
  rcases hd_dvd with ⟨c, hc⟩
  refine ⟨a * c, b - a * c, ?_⟩
  have : a * c * (n + (j : ℕ) - k) = a * (2520 : ℤ) := by rw [hc]; ring
  linarith

end Thsis.Unit40

