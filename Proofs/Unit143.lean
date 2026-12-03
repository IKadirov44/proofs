import Statements.PutnamBench.Putnam1986B3

open  Real Equiv Polynomial
open PutnamBench

namespace Thsis.Unit143

/-- Unit 143: PutnamBench.putnam_1986_b3 (Putnam 1986 B3). Prove exactly this statement; do not change it. -/
theorem proof (n p : ℕ)
    (nppos : n > 0 ∧ p > 0)
    (pprime : Nat.Prime p)
    (cong : Polynomial ℤ → Polynomial ℤ → ℤ → Prop)
    (hcong : ∀ f g m, cong f g m ↔ ∀ i : ℕ, m ∣ (f - g).coeff i)
    (f g h r s : Polynomial ℤ)
    (hcoprime : cong (r * f + s * g) 1 p)
    (hprod : cong (f * g) h p)
    : (∃ F G : Polynomial ℤ, cong F f p ∧ cong G g p ∧ cong (F * G) h (p ^ n)) := by
  have hdvd_iff : ∀ (P : Polynomial ℤ) (m : ℤ),
      (∀ i : ℕ, m ∣ P.coeff i) ↔ ∃ Q : Polynomial ℤ, P = C m * Q := by
    intro P m
    constructor
    · intro hP
      refine ⟨∑ j ∈ P.support, monomial j (P.coeff j / m), ?_⟩
      ext i
      rw [coeff_C_mul, finsetSum_coeff]
      simp_rw [coeff_monomial]
      by_cases hi : i ∈ P.support
      · rw [Finset.sum_eq_single i]
        · simp [Int.mul_ediv_cancel' (hP i)]
        · intro j _ hji
          simp [hji]
        · intro hni
          exact absurd hi hni
      · rw [Finset.sum_eq_zero]
        · simp [notMem_support_iff.mp hi]
        · intro j hj
          have hji : j ≠ i := fun h => hi (h ▸ hj)
          simp [hji]
    · rintro ⟨Q, rfl⟩ i
      rw [coeff_C_mul]
      exact dvd_mul_right m (Q.coeff i)
  have hcong_iff : ∀ A B m, cong A B m ↔ ∃ Q : Polynomial ℤ, A - B = C m * Q := by
    intro A B m
    rw [hcong, hdvd_iff]
  rcases (hcong_iff (r * f + s * g) 1 p).mp hcoprime with ⟨Q₃, hQ₃⟩
  have hmain : ∀ k : ℕ, 1 ≤ k →
      ∃ F G : Polynomial ℤ, cong F f p ∧ cong G g p ∧ cong (F * G) h ((p : ℤ) ^ k) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      refine ⟨f, g, ?_, ?_, ?_⟩
      · rw [hcong_iff]
        exact ⟨0, by simp⟩
      · rw [hcong_iff]
        exact ⟨0, by simp⟩
      · simpa using hprod
    | succ k hk ih =>
      rcases ih with ⟨F, G, hFf, hGg, hFGh⟩
      rcases (hcong_iff F f p).mp hFf with ⟨Q₁, hQ₁⟩
      rcases (hcong_iff G g p).mp hGg with ⟨Q₂, hQ₂⟩
      rcases (hcong_iff (F * G) h ((p : ℤ) ^ k)).mp hFGh with ⟨D, hD⟩
      let U : Polynomial ℤ := -D * s
      let V : Polynomial ℤ := -D * r
      let F' : Polynomial ℤ := F + C ((p : ℤ) ^ k) * U
      let G' : Polynomial ℤ := G + C ((p : ℤ) ^ k) * V
      refine ⟨F', G', ?_, ?_, ?_⟩
      · rw [hcong_iff]
        refine ⟨Q₁ + C ((p : ℤ) ^ (k - 1)) * U, ?_⟩
        have hpk : (p : ℤ) ^ k = (p : ℤ) * (p : ℤ) ^ (k - 1) := by
          conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
        calc F' - f = (F - f) + C ((p : ℤ) ^ k) * U := by ring
          _ = C (p : ℤ) * Q₁ + C ((p : ℤ) * (p : ℤ) ^ (k - 1)) * U := by rw [hQ₁, hpk]
          _ = C (p : ℤ) * (Q₁ + C ((p : ℤ) ^ (k - 1)) * U) := by
            rw [map_mul]
            ring
      · rw [hcong_iff]
        refine ⟨Q₂ + C ((p : ℤ) ^ (k - 1)) * V, ?_⟩
        have hpk : (p : ℤ) ^ k = (p : ℤ) * (p : ℤ) ^ (k - 1) := by
          conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
        calc G' - g = (G - g) + C ((p : ℤ) ^ k) * V := by ring
          _ = C (p : ℤ) * Q₂ + C ((p : ℤ) * (p : ℤ) ^ (k - 1)) * V := by rw [hQ₂, hpk]
          _ = C (p : ℤ) * (Q₂ + C ((p : ℤ) ^ (k - 1)) * V) := by
            rw [map_mul]
            ring
      · rw [hcong_iff]
        have hcop : r * F + s * G - 1 = C (p : ℤ) * (r * Q₁ + s * Q₂ + Q₃) := by
          calc r * F + s * G - 1
              = r * (F - f) + s * (G - g) + (r * f + s * g - 1) := by ring
            _ = r * (C (p : ℤ) * Q₁) + s * (C (p : ℤ) * Q₂) + C (p : ℤ) * Q₃ := by
              rw [hQ₁, hQ₂, hQ₃]
            _ = C (p : ℤ) * (r * Q₁ + s * Q₂ + Q₃) := by ring
        refine ⟨-D * (r * Q₁ + s * Q₂ + Q₃) + C ((p : ℤ) ^ (k - 1)) * (U * V), ?_⟩
        have hp2k : (p : ℤ) ^ k * (p : ℤ) ^ k = (p : ℤ) ^ (k + 1) * (p : ℤ) ^ (k - 1) := by
          rw [← pow_add, ← pow_add]
          congr 1
          omega
        have hpk1 : C ((p : ℤ) ^ (k + 1)) = C ((p : ℤ) ^ k) * C (p : ℤ) := by
          rw [pow_succ, map_mul]
        calc F' * G' - h
            = (F * G - h) + C ((p : ℤ) ^ k) * (F * V + G * U) +
                (C ((p : ℤ) ^ k) * C ((p : ℤ) ^ k)) * (U * V) := by
              dsimp only [F', G']
              ring
          _ = C ((p : ℤ) ^ k) * D + C ((p : ℤ) ^ k) * (-D * (r * F + s * G)) +
                C ((p : ℤ) ^ k * (p : ℤ) ^ k) * (U * V) := by
              rw [hD, ← map_mul]
              dsimp only [U, V]
              ring
          _ = C ((p : ℤ) ^ k) * (-D * (r * F + s * G - 1)) +
                C ((p : ℤ) ^ (k + 1) * (p : ℤ) ^ (k - 1)) * (U * V) := by
              rw [hp2k]
              ring
          _ = C ((p : ℤ) ^ k) * (-D * (C (p : ℤ) * (r * Q₁ + s * Q₂ + Q₃))) +
                C ((p : ℤ) ^ (k + 1)) * (C ((p : ℤ) ^ (k - 1)) * (U * V)) := by
              rw [hcop, map_mul]
              ring
          _ = C ((p : ℤ) ^ (k + 1)) * (-D * (r * Q₁ + s * Q₂ + Q₃) + C ((p : ℤ) ^ (k - 1)) * (U * V)) := by
              rw [hpk1]
              ring
  simpa using hmain n nppos.1

end Thsis.Unit143

