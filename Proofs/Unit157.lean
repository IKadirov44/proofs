import Statements.PutnamBench.Putnam1990B2

open Filter Topology Nat
open PutnamBench

namespace Thsis.Unit157

private lemma prod_Icc_eq_prod_fin (f : ℕ → ℝ) : ∀ n : ℕ,
    (∏ i ∈ Finset.Icc 1 n, f i) = ∏ i : Fin n, f ((i : ℕ) + 1)
  | 0 => by simp
  | n + 1 => by
    rw [Finset.prod_Icc_succ_top (by omega), prod_Icc_eq_prod_fin f n, Fin.prod_univ_castSucc]
    simp

/-- Unit 157: PutnamBench.putnam_1990_b2 (Putnam 1990 B2). Prove exactly this statement; do not change it. -/
theorem proof (x z : ℝ)
(P : ℕ → ℝ)
(xlt1 : |x| < 1)
(zgt1 : |z| > 1)
(hP : ∀ j ≥ 1, P j = (∏ i : Fin j, (1 - z * x ^ (i : ℕ))) / (∏ i : Set.Icc 1 j, (z - x ^ (i : ℕ))))
: 1 + (∑' j : Set.Ici 1, (1 + x ^ (j : ℕ)) * P j) = 0 := by
  have hx_pow_lt : ∀ k : ℕ, |x ^ k| ≤ 1 := fun k => by
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg x) xlt1.le
  have hx_pow_lt_pos : ∀ k ≥ 1, |x ^ k| < 1 := fun k hk => by
    rw [abs_pow]
    exact pow_lt_one₀ (abs_nonneg x) xlt1 (by omega)
  have hz_sub_pos : ∀ k ≥ 1, |z| - 1 ≤ |z - x ^ k| := fun k _ => by
    have h1 : |z| - |x ^ k| ≤ |z - x ^ k| := abs_sub_abs_le_abs_sub z (x ^ k)
    linarith [hx_pow_lt k]
  have hz_ne : ∀ k ≥ 1, z - x ^ k ≠ 0 := fun k _ h0 => by
    have : |z| - 1 ≤ 0 := by
      have h1 := hz_sub_pos k (by omega)
      rw [h0, abs_zero] at h1
      exact h1
    linarith
  let R : ℕ → ℝ := fun n => ∏ i : Fin n, (1 - z * x ^ ((i : ℕ) + 1)) / (z - x ^ ((i : ℕ) + 1))
  have hR0 : R 0 = 1 := by simp [R]
  have hR_succ : ∀ n : ℕ, R (n + 1) = R n * ((1 - z * x ^ (n + 1)) / (z - x ^ (n + 1))) := by
    intro n
    dsimp [R]
    rw [Fin.prod_univ_castSucc]
    simp
  have hP_rec : ∀ n : ℕ, P (n + 1) = (1 - z) / (z - x ^ (n + 1)) * R n := by
    intro n
    rw [hP (n + 1) (by omega)]
    have hnum : (∏ i : Fin (n + 1), (1 - z * x ^ (i : ℕ))) =
        (1 - z) * ∏ i : Fin n, (1 - z * x ^ ((i : ℕ) + 1)) := by
      rw [Fin.prod_univ_succ]
      simp [pow_zero]
    have hden : (∏ i : Set.Icc 1 (n + 1), (z - x ^ (i : ℕ))) =
        (∏ i : Fin n, (z - x ^ ((i : ℕ) + 1))) * (z - x ^ (n + 1)) := by
      have hcoe : (∏ i : Set.Icc 1 (n + 1), (z - x ^ (i : ℕ))) =
          ∏ i ∈ Finset.Icc 1 (n + 1), (z - x ^ i) := by
        rw [← Finset.prod_coe_sort (Finset.Icc 1 (n + 1))]
        exact Fintype.prod_equiv (Equiv.subtypeEquivRight (by simp)) _ _ (fun _ => rfl)
      rw [hcoe, Finset.prod_Icc_succ_top (by omega), prod_Icc_eq_prod_fin]
    rw [hnum, hden]
    have hR_eq : R n = (∏ i : Fin n, (1 - z * x ^ ((i : ℕ) + 1))) /
        (∏ i : Fin n, (z - x ^ ((i : ℕ) + 1))) := by
      dsimp [R]
      rw [Finset.prod_div_distrib]
    rw [hR_eq]
    have hden_ne : (∏ i : Fin n, (z - x ^ ((i : ℕ) + 1))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun i _ => hz_ne ((i : ℕ) + 1) (by omega))
    field_simp [hden_ne, hz_ne (n + 1) (by omega)]
  have h_step : ∀ n : ℕ, R n + (1 + x ^ (n + 1)) * P (n + 1) = R (n + 1) := by
    intro n
    rw [hP_rec n, hR_succ n]
    have hz1 := hz_ne (n + 1) (by omega)
    field_simp [hz1]
    ring
  have h_partial : ∀ N : ℕ, 1 + ∑ j ∈ Finset.range N, (1 + x ^ (j + 1)) * P (j + 1) = R N := by
    intro N
    induction N with
    | zero => simp [hR0]
    | succ N ih =>
      rw [Finset.sum_range_succ, ← add_assoc, ih, h_step N]
  let c : ℝ := (1 + |z|) / (2 * |z|)
  have hc_pos : 0 < c := by positivity
  have hc_lt1 : c < 1 := by
    dsimp [c]
    rw [div_lt_one (by positivity)]
    linarith
  have hx_tendsto : Tendsto (fun n : ℕ => x ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one xlt1
  have hfac_tendsto : Tendsto (fun n : ℕ => |(1 - z * x ^ n) / (z - x ^ n)|) atTop (𝓝 (1 / |z|)) := by
    have hz0 : z - 0 ≠ 0 := by
      intro h0
      have hz_eq0 : z = 0 := by linarith
      rw [hz_eq0, abs_zero] at zgt1
      linarith
    have h1 : Tendsto (fun n : ℕ => (1 - z * x ^ n) / (z - x ^ n)) atTop (𝓝 ((1 - z * 0) / (z - 0))) := by
      refine Tendsto.div ?_ ?_ hz0
      · exact tendsto_const_nhds.sub (tendsto_const_nhds.mul hx_tendsto)
      · exact tendsto_const_nhds.sub hx_tendsto
    simpa [abs_div, abs_one] using h1.abs
  have h1z_lt_c : 1 / |z| < c := by
    dsimp [c]
    have hzpos : 0 < |z| := by linarith
    rw [div_lt_div_iff₀ hzpos (by positivity)]
    nlinarith
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hfac_tendsto.eventually (Iio_mem_nhds h1z_lt_c))
  have hR_bound : ∀ k : ℕ, |R (N₀ + k)| ≤ |R N₀| * c ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← add_assoc, hR_succ, abs_mul, pow_succ]
      have hk : |(1 - z * x ^ (N₀ + k + 1)) / (z - x ^ (N₀ + k + 1))| ≤ c :=
        (hN₀ (N₀ + k + 1) (by omega)).le
      calc |R (N₀ + k)| * |(1 - z * x ^ (N₀ + k + 1)) / (z - x ^ (N₀ + k + 1))|
          ≤ (|R N₀| * c ^ k) * c := mul_le_mul ih hk (abs_nonneg _) (mul_nonneg (abs_nonneg _) (pow_nonneg hc_pos.le k))
        _ = |R N₀| * (c ^ k * c) := by ring
  have hR_tendsto : Tendsto R atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hc_pow : Tendsto (fun k : ℕ => |R N₀| * c ^ k) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hc_pos.le hc_lt1)
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hc_pow) ε hε
    refine ⟨N₀ + K, fun n hn => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show N₀ ≤ n by omega)
    have hkK : K ≤ k := by omega
    rw [Real.dist_eq, sub_zero]
    calc |R (N₀ + k)| ≤ |R N₀| * c ^ k := hR_bound k
      _ < ε := by
        have hk := hK k hkK
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (abs_nonneg _) (pow_nonneg hc_pos.le k))] at hk
        exact hk
  have h_summable_nat : Summable (fun n : ℕ => (1 + x ^ (n + 1)) * P (n + 1)) := by
    let C : ℝ := 2 * (|1 - z| / (|z| - 1)) * |R N₀|
    have hC_nonneg : 0 ≤ C := by
      have : 0 < |z| - 1 := by linarith
      positivity
    have h_geom : Summable (fun k : ℕ => C * c ^ k) :=
      (summable_geometric_of_lt_one hc_pos.le hc_lt1).mul_left C
    have h_shift : Summable (fun k : ℕ => (1 + x ^ (N₀ + k + 1)) * P (N₀ + k + 1)) := by
      refine Summable.of_norm_bounded h_geom ?_
      intro k
      rw [Real.norm_eq_abs, abs_mul, hP_rec (N₀ + k), abs_mul, abs_div]
      have h1x : |1 + x ^ (N₀ + k + 1)| ≤ 2 := by
        calc |1 + x ^ (N₀ + k + 1)| ≤ |(1 : ℝ)| + |x ^ (N₀ + k + 1)| := abs_add_le _ _
          _ ≤ 1 + 1 := by rw [abs_one]; linarith [hx_pow_lt (N₀ + k + 1)]
          _ = 2 := by norm_num
      have hden : |z| - 1 ≤ |z - x ^ (N₀ + k + 1)| := hz_sub_pos (N₀ + k + 1) (by omega)
      have hden_pos : 0 < |z| - 1 := by linarith
      have hfrac : |1 - z| / |z - x ^ (N₀ + k + 1)| ≤ |1 - z| / (|z| - 1) :=
        div_le_div_of_nonneg_left (abs_nonneg _) hden_pos hden
      calc |1 + x ^ (N₀ + k + 1)| * (|1 - z| / |z - x ^ (N₀ + k + 1)| * |R (N₀ + k)|)
          ≤ 2 * (|1 - z| / (|z| - 1) * (|R N₀| * c ^ k)) := by
            refine mul_le_mul h1x (mul_le_mul hfrac (hR_bound k) (abs_nonneg _) (by positivity))
              (by positivity) (by norm_num)
        _ = C * c ^ k := by dsimp [C]; ring
    have h_eq : (fun n : ℕ => (1 + x ^ (n + (N₀ + 1))) * P (n + (N₀ + 1))) =
        (fun k : ℕ => (1 + x ^ (N₀ + k + 1)) * P (N₀ + k + 1)) :=
      funext fun n => by
        rw [show n + (N₀ + 1) = N₀ + n + 1 by omega]
    exact (summable_nat_add_iff N₀).mp (by simpa [add_assoc] using (h_eq ▸ h_shift))
  let e : ℕ ≃ Set.Ici 1 :=
    { toFun := fun n => ⟨n + 1, by simp⟩
      invFun := fun j => (j : ℕ) - 1
      left_inv := fun n => by simp
      right_inv := fun j => by ext; dsimp; have hj := j.2; rw [Set.mem_Ici] at hj; omega }
  have h_summable_Ici : Summable (fun j : Set.Ici 1 => (1 + x ^ (j : ℕ)) * P j) :=
    e.summable_iff.mp h_summable_nat
  have h_tsum_eq : (∑' j : Set.Ici 1, (1 + x ^ (j : ℕ)) * P j) =
      ∑' n : ℕ, (1 + x ^ (n + 1)) * P (n + 1) := by
    rw [← e.tsum_eq]
    rfl
  rw [h_tsum_eq]
  have h_sum_tendsto : Tendsto (fun N : ℕ => 1 + ∑ j ∈ Finset.range N, (1 + x ^ (j + 1)) * P (j + 1))
      atTop (𝓝 (1 + ∑' n : ℕ, (1 + x ^ (n + 1)) * P (n + 1))) :=
    tendsto_const_nhds.add h_summable_nat.hasSum.tendsto_sum_nat
  have h_sum_tendsto' : Tendsto (fun N : ℕ => 1 + ∑ j ∈ Finset.range N, (1 + x ^ (j + 1)) * P (j + 1))
      atTop (𝓝 0) := by
    simpa only [h_partial] using hR_tendsto
  exact tendsto_nhds_unique h_sum_tendsto h_sum_tendsto'

end Thsis.Unit157
