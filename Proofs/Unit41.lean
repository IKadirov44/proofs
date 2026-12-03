import Statements.PutnamBench.Putnam1966B3

open Topology Filter
open PutnamBench

namespace Thsis.Unit41

/-- Unit 41: PutnamBench.putnam_1966_b3 (Putnam 1966 B3). Prove exactly this statement; do not change it. -/
theorem proof (p : ℕ → ℝ)
(hpos : ∀ n : ℕ, p n > 0)
(hconv : ∃ r : ℝ, Tendsto (fun m : ℕ => ∑ n ∈ Finset.Icc 1 m, 1/(p n)) atTop (𝓝 r))
: ∃ r : ℝ, Tendsto (fun m : ℕ => ∑ n ∈ Finset.Icc 1 m, (p n) * n^2/(∑ i ∈ Finset.Icc 1 n, p i)^2) atTop (𝓝 r) := by
  rcases hconv with ⟨R, hR⟩
  let A : ℕ → ℝ := fun m => ∑ n ∈ Finset.Icc 1 m, 1 / (p n)
  let S : ℕ → ℝ := fun n => ∑ i ∈ Finset.Icc 1 n, p i
  let term : ℕ → ℝ := fun n => (p n) * (n : ℝ) ^ 2 / (S n) ^ 2
  let T : ℕ → ℝ := fun m => ∑ n ∈ Finset.Icc 1 m, term n
  have hS_pos : ∀ n ≥ 1, 0 < S n := by
    intro n hn
    dsimp [S]
    refine Finset.sum_pos (fun i _ => hpos i) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩
  have hS_succ : ∀ n : ℕ, S (n + 1) = S n + p (n + 1) := by
    intro n
    dsimp [S]
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.sum_insert (by simp)]
    ring
  have hterm_nonneg : ∀ n : ℕ, 0 ≤ term n := by
    intro n
    dsimp [term]
    have := (hpos n).le
    positivity
  have hT_mono : Monotone T := by
    intro a b hab
    dsimp [T]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hab)
      (fun i _ _ => hterm_nonneg i)
  have hA_mono : Monotone A := by
    intro a b hab
    dsimp [A]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hab)
      (fun i _ _ => by have := hpos i; positivity)
  have hA_le_R : ∀ m : ℕ, A m ≤ R := fun m => hA_mono.ge_of_tendsto hR m
  have hT_bound : ∀ m : ℕ, T m ≤ 9 * R + 4 / p 1 := by
    intro m
    by_cases hm0 : m = 0
    · subst hm0
      have hT0 : T 0 = 0 := by simp [T]
      have hA1 : 1 / p 1 ≤ R := by simpa [A] using hA_le_R 1
      have hp1 : 0 < p 1 := hpos 1
      rw [hT0]
      have h1 : 0 < 1 / p 1 := by positivity
      have h4 : 0 < 4 / p 1 := by positivity
      linarith
    have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
    have hT_split : T m = term 1 + ∑ n ∈ Finset.Icc 2 m, term n := by
      dsimp [T]
      have hIcc : Finset.Icc 1 m = insert 1 (Finset.Icc 2 m) := by
        ext i
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hIcc, Finset.sum_insert (by simp)]
    have hstep_le : ∀ n ≥ 2, term n ≤
        (2 * (n : ℝ) - 1) / S (n - 1) - ((n : ℝ) ^ 2 / S n - ((n - 1 : ℕ) : ℝ) ^ 2 / S (n - 1)) := by
      intro n hn2
      have hn1 : 1 ≤ n := by omega
      have hnm1 : 1 ≤ n - 1 := by omega
      have hSn : 0 < S n := hS_pos n hn1
      have hSn1 : 0 < S (n - 1) := hS_pos (n - 1) hnm1
      have hpn : S n - S (n - 1) = p n := by
        have h := hS_succ (n - 1)
        rw [Nat.sub_add_cancel hn1] at h
        linarith
      have hSn_le : S (n - 1) ≤ S n := by
        have := hpos n
        linarith
      have h1 : term n ≤ (p n) * (n : ℝ) ^ 2 / (S (n - 1) * S n) := by
        dsimp [term]
        refine div_le_div_of_nonneg_left (by have := hpos n; positivity) (by positivity) ?_
        calc S (n - 1) * S n ≤ S n * S n := mul_le_mul_of_nonneg_right hSn_le hSn.le
          _ = S n ^ 2 := (sq _).symm
      have h2 : (p n) * (n : ℝ) ^ 2 / (S (n - 1) * S n) =
          (2 * (n : ℝ) - 1) / S (n - 1) - ((n : ℝ) ^ 2 / S n - ((n - 1 : ℕ) : ℝ) ^ 2 / S (n - 1)) := by
        rw [← hpn, Nat.cast_sub hn1]
        field_simp
        ring
      linarith
    have hsum_step : ∑ n ∈ Finset.Icc 2 m, term n ≤
        ∑ n ∈ Finset.Icc 2 m, (2 * (n : ℝ) - 1) / S (n - 1) -
        ∑ n ∈ Finset.Icc 2 m, ((n : ℝ) ^ 2 / S n - ((n - 1 : ℕ) : ℝ) ^ 2 / S (n - 1)) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_le_sum fun n hn => hstep_le n (Finset.mem_Icc.mp hn).1
    have htelescope : ∑ n ∈ Finset.Icc 2 m, ((n : ℝ) ^ 2 / S n - ((n - 1 : ℕ) : ℝ) ^ 2 / S (n - 1)) =
        (m : ℝ) ^ 2 / S m - 1 / S 1 := by
      clear hm0 hT_split hsum_step hstep_le
      induction m, hm1 using Nat.le_induction with
      | base => simp
      | succ k hk ih =>
        have hIcc : Finset.Icc 2 (k + 1) = insert (k + 1) (Finset.Icc 2 k) := by
          ext i
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        rw [hIcc, Finset.sum_insert (by simp), ih]
        simp only [Nat.add_sub_cancel]
        ring
    have htele_ge : - (1 / S 1) ≤ ∑ n ∈ Finset.Icc 2 m, ((n : ℝ) ^ 2 / S n - ((n - 1 : ℕ) : ℝ) ^ 2 / S (n - 1)) := by
      rw [htelescope]
      have hSm : 0 < S m := hS_pos m hm1
      have : 0 ≤ (m : ℝ) ^ 2 / S m := by positivity
      linarith
    have hreindex : ∑ n ∈ Finset.Icc 2 m, (2 * (n : ℝ) - 1) / S (n - 1) =
        ∑ k ∈ Finset.Icc 1 (m - 1), (2 * (k : ℝ) + 1) / S k := by
      refine Finset.sum_bij (fun n _ => n - 1) ?_ ?_ ?_ ?_
      · intro n hn
        simp only [Finset.mem_Icc] at hn ⊢
        omega
      · intro n₁ hn₁ n₂ hn₂ h
        simp only [Finset.mem_Icc] at hn₁ hn₂
        omega
      · intro k hk
        simp only [Finset.mem_Icc] at hk
        refine ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro n hn
        have hn1 : 1 ≤ n := by
          simp only [Finset.mem_Icc] at hn
          omega
        rw [Nat.cast_sub hn1]
        ring_nf
    have hsq_bound : ∀ k : ℕ, 1 ≤ k → (2 * (k : ℝ) + 1) / S k ≤ (1 / 2) * term k + (9 / 2) * (1 / p k) := by
      intro k hk
      have hk_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hSk : 0 < S k := hS_pos k hk
      have hpk : 0 < p k := hpos k
      have h2k1 : (2 * (k : ℝ) + 1) / S k ≤ 3 * (k : ℝ) / S k := by
        refine div_le_div_of_nonneg_right (by linarith) hSk.le
      have hdiff_nonneg : 0 ≤ (1 / (2 * p k)) * ((p k) * (k : ℝ) / S k - 3) ^ 2 := by positivity
      have hid : (1 / (2 * p k)) * ((p k) * (k : ℝ) / S k - 3) ^ 2 =
          (1 / 2) * term k + (9 / 2) * (1 / p k) - 3 * (k : ℝ) / S k := by
        dsimp [term]
        field_simp
        ring
      linarith
    have hsum_k : ∑ k ∈ Finset.Icc 1 (m - 1), (2 * (k : ℝ) + 1) / S k ≤
        (1 / 2) * T (m - 1) + (9 / 2) * A (m - 1) := by
      calc ∑ k ∈ Finset.Icc 1 (m - 1), (2 * (k : ℝ) + 1) / S k
          ≤ ∑ k ∈ Finset.Icc 1 (m - 1), ((1 / 2) * term k + (9 / 2) * (1 / p k)) :=
            Finset.sum_le_sum fun k hk => hsq_bound k (Finset.mem_Icc.mp hk).1
        _ = (1 / 2) * T (m - 1) + (9 / 2) * A (m - 1) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hTm1 : T (m - 1) ≤ T m := hT_mono (Nat.sub_le m 1)
    have hAm1 : A (m - 1) ≤ R := hA_le_R (m - 1)
    have hS1 : S 1 = p 1 := by simp [S]
    have hterm1 : term 1 = 1 / p 1 := by
      dsimp [term]
      rw [hS1]
      have := hpos 1
      simp only [Nat.cast_one, one_pow, mul_one]
      field_simp
    rw [hS1] at htele_ge
    have h4 : 4 / p 1 = 4 * (1 / p 1) := by ring
    rw [h4]
    linarith [hT_split, hsum_step, htele_ge, hreindex, hsum_k, hTm1, hAm1, hterm1]
  exact ⟨⨆ m : ℕ, T m, tendsto_atTop_ciSup hT_mono ⟨9 * R + 4 / p 1,
    fun x ⟨m, hm⟩ => hm ▸ hT_bound m⟩⟩

end Thsis.Unit41
