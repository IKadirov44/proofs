import Statements.PutnamBench.Putnam1988B6

open Set Filter Topology
open PutnamBench

namespace Thsis.Unit153

/-- Unit 153: PutnamBench.putnam_1988_b6 (Putnam 1988 B6). Prove exactly this statement; do not change it. -/
theorem proof (trinums : Set ℤ)
(htrinums : trinums = {t : ℤ | ∃ n : ℤ, t ≥ 0 ∧ t = (n * (n + 1)) / 2})
: {(a, b) : ℤ × ℤ | ∀ t > 0, (a * t + b) ∈ trinums ↔ t ∈ trinums}.encard = ⊤ := by
  rw [Set.encard_eq_top_iff]
  let f : ℕ → ℤ × ℤ := fun k => ((2 * (k : ℤ) + 1) ^ 2, ((k : ℤ) * ((k : ℤ) + 1)) / 2)
  have hf_inj : Function.Injective f := by
    intro k₁ k₂ heq
    have h1 : (2 * (k₁ : ℤ) + 1) ^ 2 = (2 * (k₂ : ℤ) + 1) ^ 2 := congr_arg Prod.fst heq
    nlinarith
  refine Set.infinite_of_injective_forall_mem hf_inj ?_
  intro k t ht
  rw [htrinums]
  simp only [Set.mem_ofPred_eq]
  have hb_mul : 2 * (((k : ℤ) * ((k : ℤ) + 1)) / 2) = (k : ℤ) * ((k : ℤ) + 1) := by
    have heven : (2 : ℤ) ∣ (k : ℤ) * ((k : ℤ) + 1) := by
      rcases Nat.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · exact ⟨(r : ℤ) * (2 * (r : ℤ) + 1), by push_cast; ring⟩
      · exact ⟨(2 * (r : ℤ) + 1) * ((r : ℤ) + 1), by push_cast; ring⟩
    exact Int.mul_ediv_cancel' heven
  constructor
  · rintro ⟨m, hnonneg, hm⟩
    have hm_mul : 2 * ((2 * (k : ℤ) + 1) ^ 2 * t + (k : ℤ) * ((k : ℤ) + 1) / 2) = m * (m + 1) := by
      have heven : (2 : ℤ) ∣ m * (m + 1) := by
        rcases Int.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
        · exact ⟨r * (2 * r + 1), by ring⟩
        · exact ⟨(2 * r + 1) * (r + 1), by ring⟩
      calc 2 * ((2 * (k : ℤ) + 1) ^ 2 * t + (k : ℤ) * ((k : ℤ) + 1) / 2)
          = 2 * (m * (m + 1) / 2) := by rw [← hm]
        _ = m * (m + 1) := Int.mul_ediv_cancel' heven
    have hsq : (2 * (k : ℤ) + 1) ^ 2 * (8 * t + 1) = (2 * m + 1) ^ 2 := by
      linarith [hb_mul, hm_mul]
    have hdvd : (2 * (k : ℤ) + 1) ∣ (2 * m + 1) := by
      let A : ℕ := (2 * (k : ℤ) + 1).natAbs
      let B : ℕ := (2 * m + 1).natAbs
      let C : ℕ := (8 * t + 1).toNat
      have hA_pos : 0 < A := by dsimp only [A]; omega
      have hsq_nat : A ^ 2 * C = B ^ 2 := by
        zify
        have hC : ((C : ℕ) : ℤ) = 8 * t + 1 := Int.toNat_of_nonneg (by omega)
        rw [hC]
        calc ((A : ℤ) ^ 2 * (8 * t + 1))
            = (2 * (k : ℤ) + 1) ^ 2 * (8 * t + 1) := by simp [A]
          _ = (2 * m + 1) ^ 2 := hsq
          _ = (B : ℤ) ^ 2 := by simp [B]
      have hAB_sq : A ^ 2 ∣ B ^ 2 := ⟨C, hsq_nat.symm⟩
      let g := Nat.gcd A B
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left B hA_pos
      have hcop : Nat.Coprime (A / g) (B / g) := Nat.coprime_div_gcd_div_gcd hg_pos
      have hA_eq : A = (A / g) * g := (Nat.div_mul_cancel (Nat.gcd_dvd_left A B)).symm
      have hB_eq : B = (B / g) * g := (Nat.div_mul_cancel (Nat.gcd_dvd_right A B)).symm
      have hdvd_div : (A / g) ^ 2 ∣ (B / g) ^ 2 := by
        have h1 : (A / g) ^ 2 * g ^ 2 ∣ (B / g) ^ 2 * g ^ 2 := by
          rw [← mul_pow, ← mul_pow, ← hA_eq, ← hB_eq]
          exact hAB_sq
        exact Nat.dvd_of_mul_dvd_mul_right (by positivity) h1
      have hcop_sq : Nat.Coprime ((A / g) ^ 2) ((B / g) ^ 2) := hcop.pow 2 2
      have h1 : (A / g) ^ 2 = 1 := Nat.dvd_one.mp (hcop_sq.dvd_of_dvd_mul_left (by simpa using hdvd_div))
      have hAg1 : A / g = 1 := by nlinarith
      have hAg : A = g := by rw [hA_eq, hAg1, one_mul]
      have hdvd_nat : A ∣ B := hAg ▸ Nat.gcd_dvd_right A B
      exact Int.natAbs_dvd_natAbs.mp hdvd_nat
    rcases hdvd with ⟨q, hq⟩
    have h8t1 : 8 * t + 1 = q ^ 2 := by
      have hmul : (2 * (k : ℤ) + 1) ^ 2 * (8 * t + 1) = (2 * (k : ℤ) + 1) ^ 2 * q ^ 2 := by
        calc (2 * (k : ℤ) + 1) ^ 2 * (8 * t + 1) = (2 * m + 1) ^ 2 := hsq
          _ = ((2 * (k : ℤ) + 1) * q) ^ 2 := by rw [hq]
          _ = (2 * (k : ℤ) + 1) ^ 2 * q ^ 2 := by ring
      exact mul_left_cancel₀ (by positivity) hmul
    have hq_odd : Odd q := by
      rw [← Int.odd_pow' (by norm_num : 2 ≠ 0), ← h8t1]
      exact ⟨4 * t, by ring⟩
    rcases hq_odd with ⟨n, rfl⟩
    refine ⟨n, by omega, ?_⟩
    have ht_eq : 2 * t = n * (n + 1) := by linarith [h8t1]
    rw [← ht_eq]
    omega
  · rintro ⟨n, _, rfl⟩
    have hn_mul : 2 * (n * (n + 1) / 2) = n * (n + 1) := by
      have heven : (2 : ℤ) ∣ n * (n + 1) := by
        rcases Int.even_or_odd n with ⟨r, rfl⟩ | ⟨r, rfl⟩
        · exact ⟨r * (2 * r + 1), by ring⟩
        · exact ⟨(2 * r + 1) * (r + 1), by ring⟩
      exact Int.mul_ediv_cancel' heven
    refine ⟨(2 * (k : ℤ) + 1) * n + k, by positivity, ?_⟩
    have hcalc : 2 * ((2 * (k : ℤ) + 1) ^ 2 * (n * (n + 1) / 2) + (k : ℤ) * ((k : ℤ) + 1) / 2) =
        ((2 * (k : ℤ) + 1) * n + k) * (((2 * (k : ℤ) + 1) * n + k) + 1) := by
      linear_combination (2 * (k : ℤ) + 1) ^ 2 * hn_mul + hb_mul
    omega

end Thsis.Unit153

