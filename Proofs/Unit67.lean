import Statements.PutnamBench.Putnam1969B3

open Matrix Filter Topology Set Nat
open PutnamBench

namespace Thsis.Unit67

/-- Unit 67: PutnamBench.putnam_1969_b3 (Putnam 1969 B3). Prove exactly this statement; do not change it. -/
theorem proof (T : ℕ → ℝ)
(hT1 : ∀ n : ℕ, n ≥ 1 → (T n) * (T (n + 1)) = n)
(hT2 : Tendsto (fun n => (T n)/(T (n + 1))) atTop (𝓝 1))
: Real.pi * (T 1)^2 = 2 := by
  have hT_ne : ∀ n : ℕ, n ≥ 1 → T n ≠ 0 := by
    intro n hn h0
    have h := hT1 n hn
    rw [h0, zero_mul] at h
    have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    linarith
  have h_wallis : ∀ k : ℕ, T (2 * k + 1) / T (2 * k + 2) = (T 1) ^ 2 * Real.Wallis.W k := by
    intro k
    induction k with
    | zero =>
      have h12 : T 1 * T 2 = 1 := by simpa using hT1 1 (by omega)
      have hT1_ne : T 1 ≠ 0 := hT_ne 1 (by omega)
      have hT2_ne : T 2 ≠ 0 := hT_ne 2 (by omega)
      simp only [mul_zero, zero_add, Real.Wallis.W, Finset.prod_range_zero, mul_one]
      field_simp [hT1_ne, hT2_ne]
      linarith
    | succ k ih =>
      have h1 : T (2 * k + 1) * T (2 * k + 2) = ((2 * k + 1 : ℕ) : ℝ) := hT1 (2 * k + 1) (by omega)
      have h2 : T (2 * k + 2) * T (2 * k + 3) = ((2 * k + 2 : ℕ) : ℝ) := hT1 (2 * k + 2) (by omega)
      have h3 : T (2 * k + 3) * T (2 * k + 4) = ((2 * k + 3 : ℕ) : ℝ) := hT1 (2 * k + 3) (by omega)
      have hT2k1_ne : T (2 * k + 1) ≠ 0 := hT_ne (2 * k + 1) (by omega)
      have hT2k2_ne : T (2 * k + 2) ≠ 0 := hT_ne (2 * k + 2) (by omega)
      have hT2k3_ne : T (2 * k + 3) ≠ 0 := hT_ne (2 * k + 3) (by omega)
      have hT2k4_ne : T (2 * k + 4) ≠ 0 := hT_ne (2 * k + 4) (by omega)
      have h_step : T (2 * (k + 1) + 1) / T (2 * (k + 1) + 2) =
          (T (2 * k + 1) / T (2 * k + 2)) *
            ((2 * (k : ℝ) + 2) / (2 * k + 1) * ((2 * k + 2) / (2 * k + 3))) := by
        have hk1 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
        have hk3 : (2 * (k : ℝ) + 3) ≠ 0 := by positivity
        have h_2k3 : T (2 * (k + 1) + 1) = T (2 * k + 3) := by ring_nf
        have h_2k4 : T (2 * (k + 1) + 2) = T (2 * k + 4) := by ring_nf
        rw [h_2k3, h_2k4]
        push_cast at h1 h2 h3
        have h_T2k3_eq : T (2 * k + 3) = (2 * (k : ℝ) + 2) / T (2 * k + 2) := by
          field_simp [hT2k2_ne]; linarith
        have h_T2k4_eq : T (2 * k + 4) = (2 * (k : ℝ) + 3) / T (2 * k + 3) := by
          field_simp [hT2k3_ne]; linarith
        have h_T2k2_eq : T (2 * k + 2) = (2 * (k : ℝ) + 1) / T (2 * k + 1) := by
          field_simp [hT2k1_ne]; linarith
        rw [h_T2k4_eq, h_T2k3_eq]
        field_simp [hT2k2_ne, hk1, hk3]
        rw [mul_comm (T (2 * k + 2)) (T (2 * k + 1)), h1]
      rw [h_step, ih, Real.Wallis.W_succ]
      ring
  have h_sub : Tendsto (fun k : ℕ => T (2 * k + 1) / T (2 * k + 2)) atTop (𝓝 1) := by
    have h_mono : Tendsto (fun k : ℕ => 2 * k + 1) atTop atTop :=
      tendsto_atTop_mono (fun k => by change k ≤ 2 * k + 1; omega) tendsto_id
    simpa [Function.comp_def, Nat.add_assoc] using hT2.comp h_mono
  have h_lim : Tendsto (fun k : ℕ => (T 1) ^ 2 * Real.Wallis.W k) atTop (𝓝 ((T 1) ^ 2 * (Real.pi / 2))) :=
    Real.Wallis.tendsto_W_nhds_pi_div_two.const_mul ((T 1) ^ 2)
  have h_eq : (T 1) ^ 2 * (Real.pi / 2) = 1 := by
    refine tendsto_nhds_unique h_lim ?_
    simpa [← h_wallis] using h_sub
  linarith

end Thsis.Unit67
