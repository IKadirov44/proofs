import Statements.PutnamBench.Putnam1964B5

open Set Function Filter Topology
open PutnamBench

namespace Thsis.Unit23

/-- Unit 23: PutnamBench.putnam_1964_b5 (Putnam 1964 B5). Prove exactly this statement; do not change it. -/
theorem proof (a b : ℕ → ℕ)
(ha : StrictMono a ∧ ∀ n : ℕ, a n > 0)
(hb : b 0 = a 0 ∧ ∀ n : ℕ, b (n + 1) = lcm (b n) (a (n + 1)))
: (∃ L : ℝ, Tendsto (fun N ↦ ∑ n ∈ Finset.range N, (1 : ℝ) / b n) atTop (𝓝 L)) := by
  have hb_pos : ∀ n, 0 < b n := by
    intro n
    induction n with
    | zero => rw [hb.1]; exact ha.2 0
    | succ n ih =>
      rw [hb.2 n]
      exact Nat.lcm_pos ih (ha.2 (n + 1))
  have ha_dvd_b : ∀ n, a n ∣ b n := by
    intro n
    cases n with
    | zero => rw [hb.1]
    | succ n => rw [hb.2 n]; exact Nat.dvd_lcm_right _ _
  have hb_dvd_step : ∀ n, b n ∣ b (n + 1) := by
    intro n
    rw [hb.2 n]
    exact Nat.dvd_lcm_left _ _
  have hb_dvd : ∀ {m n}, m ≤ n → b m ∣ b n := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base => exact dvd_refl _
    | succ k _ ih => exact dvd_trans ih (hb_dvd_step k)
  have hb_mono : Monotone b := by
    intro m n hmn
    exact Nat.le_of_dvd (hb_pos n) (hb_dvd hmn)
  have hdiv_card : ∀ d : ℕ, 0 < d → (Nat.divisors d).card ≤ 2 * Nat.sqrt d := by
    intro d hd
    let s1 := (Nat.divisors d).filter (fun k => k ≤ Nat.sqrt d)
    let s2 := (Nat.divisors d).filter (fun k => d / k ≤ Nat.sqrt d)
    have hcover : Nat.divisors d ⊆ s1 ∪ s2 := by
      intro k hk
      rw [Finset.mem_union]
      by_cases h1 : k ≤ Nat.sqrt d
      · exact Or.inl (Finset.mem_filter.mpr ⟨hk, h1⟩)
      · right
        apply Finset.mem_filter.mpr
        refine ⟨hk, ?_⟩
        have hkdvd : k ∣ d := (Nat.mem_divisors.mp hk).1
        have hmul : k * (d / k) = d := Nat.mul_div_cancel' hkdvd
        by_contra h2
        have hlt1 : Nat.sqrt d + 1 ≤ k := by omega
        have hlt2 : Nat.sqrt d + 1 ≤ d / k := by omega
        have hsq : (Nat.sqrt d + 1) * (Nat.sqrt d + 1) ≤ k * (d / k) :=
          Nat.mul_le_mul hlt1 hlt2
        have hgt : d < (Nat.sqrt d + 1) * (Nat.sqrt d + 1) := Nat.lt_succ_sqrt d
        omega
    have hs1_le : s1.card ≤ Nat.sqrt d := by
      have hsub : s1 ⊆ Finset.Icc 1 (Nat.sqrt d) := by
        intro k hk
        rcases Finset.mem_filter.mp hk with ⟨hkd, hkle⟩
        have hkpos : 0 < k := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hkd).1 hd
        exact Finset.mem_Icc.mpr ⟨hkpos, hkle⟩
      exact le_trans (Finset.card_le_card hsub) (by simp)
    have hs2_le : s2.card ≤ Nat.sqrt d := by
      have hinj : Set.InjOn (fun k => d / k) (s2 : Set ℕ) := by
        intro k₁ hk₁ k₂ hk₂ heq
        have hd₁ : k₁ ∣ d := (Nat.mem_divisors.mp (Finset.mem_filter.mp hk₁).1).1
        have hd₂ : k₂ ∣ d := (Nat.mem_divisors.mp (Finset.mem_filter.mp hk₂).1).1
        have hpos1 : 0 < d / k₁ := Nat.div_pos (Nat.le_of_dvd hd hd₁) (Nat.pos_of_dvd_of_pos hd₁ hd)
        have hm1 : k₁ * (d / k₁) = d := Nat.mul_div_cancel' hd₁
        have hm2 : k₂ * (d / k₂) = d := Nat.mul_div_cancel' hd₂
        dsimp only at heq
        rw [← heq] at hm2
        exact Nat.eq_of_mul_eq_mul_right hpos1 (hm1.trans hm2.symm)
      have hmaps : s2.image (fun k => d / k) ⊆ Finset.Icc 1 (Nat.sqrt d) := by
        intro q hq
        rcases Finset.mem_image.mp hq with ⟨k, hk, rfl⟩
        rcases Finset.mem_filter.mp hk with ⟨hkd, hqle⟩
        have hkdvd : k ∣ d := (Nat.mem_divisors.mp hkd).1
        have hqpos : 0 < d / k := Nat.div_pos (Nat.le_of_dvd hd hkdvd) (Nat.pos_of_dvd_of_pos hkdvd hd)
        exact Finset.mem_Icc.mpr ⟨hqpos, hqle⟩
      have hcard_eq : (s2.image (fun k => d / k)).card = s2.card :=
        Finset.card_image_of_injOn hinj
      rw [← hcard_eq]
      exact le_trans (Finset.card_le_card hmaps) (by simp)
    have hle := le_trans (Finset.card_le_card hcover) (Finset.card_union_le s1 s2)
    omega
  set r : ℝ := 1 / Real.sqrt 2
  have hr_nonneg : 0 ≤ r := by dsimp [r]; positivity
  have hr_lt_one : r < 1 := by
    dsimp [r]
    rw [div_lt_one (Real.sqrt_pos.mpr (by norm_num))]
    have h1 : (1 : ℝ) < 2 := by norm_num
    simpa using Real.sqrt_lt_sqrt (by norm_num) h1
  set B : ℝ := 2 / (1 - r)
  have hbdd : ∀ N : ℕ, ∑ n ∈ Finset.range N, (1 : ℝ) / b n ≤ B := by
    intro N
    let D : Finset ℕ := (Finset.range N).image b
    have hsum_fib : ∑ n ∈ Finset.range N, (1 : ℝ) / b n =
        ∑ d ∈ D, ∑ n ∈ (Finset.range N).filter (fun n => b n = d), (1 : ℝ) / b n :=
      (Finset.sum_fiberwise_of_maps_to (fun n hn => Finset.mem_image_of_mem b hn) _).symm
    rw [hsum_fib]
    have hterm_le : ∀ d ∈ D, ∑ n ∈ (Finset.range N).filter (fun n => b n = d), (1 : ℝ) / b n ≤
        2 / Real.sqrt (d : ℝ) := by
      intro d hdD
      rcases Finset.mem_image.mp hdD with ⟨n₀, _, rfl⟩
      set d := b n₀
      have hd_pos : 0 < d := hb_pos n₀
      have hconst : ∑ n ∈ (Finset.range N).filter (fun n => b n = d), (1 : ℝ) / b n =
          (((Finset.range N).filter (fun n => b n = d)).card : ℝ) / (d : ℝ) := by
        calc ∑ n ∈ (Finset.range N).filter (fun n => b n = d), (1 : ℝ) / b n
            = ∑ _n ∈ (Finset.range N).filter (fun n => b n = d), (1 : ℝ) / d := by
              apply Finset.sum_congr rfl
              intro n hn
              rw [(Finset.mem_filter.mp hn).2]
          _ = (((Finset.range N).filter (fun n => b n = d)).card : ℝ) / (d : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
      rw [hconst]
      have hcard_le : ((Finset.range N).filter (fun n => b n = d)).card ≤ (Nat.divisors d).card := by
        have himg : (((Finset.range N).filter (fun n => b n = d)).image a) ⊆ Nat.divisors d := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨n, hn, rfl⟩
          have hbn : b n = d := (Finset.mem_filter.mp hn).2
          exact Nat.mem_divisors.mpr ⟨hbn ▸ ha_dvd_b n, ne_of_gt hd_pos⟩
        rw [← Finset.card_image_of_injective _ ha.1.injective]
        exact Finset.card_le_card himg
      have hcard_sqrt : (((Finset.range N).filter (fun n => b n = d)).card : ℝ) ≤ 2 * Real.sqrt (d : ℝ) := by
        have h1 : ((Finset.range N).filter (fun n => b n = d)).card ≤ 2 * Nat.sqrt d :=
          le_trans hcard_le (hdiv_card d hd_pos)
        have h2 : (Nat.sqrt d : ℝ) ≤ Real.sqrt (d : ℝ) := by
          rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
          have : Nat.sqrt d * Nat.sqrt d ≤ d := Nat.sqrt_le d
          exact_mod_cast (by simpa [sq] using this : (Nat.sqrt d : ℕ) ^ 2 ≤ d)
        have h1' : (((Finset.range N).filter (fun n => b n = d)).card : ℝ) ≤ 2 * (Nat.sqrt d : ℝ) := by
          exact_mod_cast h1
        linarith
      have hd_rpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
      have hsqrt_pos : (0 : ℝ) < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_rpos
      calc (((Finset.range N).filter (fun n => b n = d)).card : ℝ) / (d : ℝ)
          ≤ (2 * Real.sqrt (d : ℝ)) / (d : ℝ) := div_le_div_of_nonneg_right hcard_sqrt (le_of_lt hd_rpos)
        _ = 2 / Real.sqrt (d : ℝ) := by
          have hsq : Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) = (d : ℝ) := Real.mul_self_sqrt (le_of_lt hd_rpos)
          field_simp
          linarith
    have hstep1 : ∑ d ∈ D, ∑ n ∈ (Finset.range N).filter (fun n => b n = d), (1 : ℝ) / b n ≤
        ∑ d ∈ D, 2 / Real.sqrt (d : ℝ) := Finset.sum_le_sum hterm_le
    let e : Fin D.card ↪o ℕ := D.orderEmbOfFin rfl
    have he_mem : ∀ i : Fin D.card, e i ∈ D := fun i => D.orderEmbOfFin_mem rfl i
    have he_dvd : ∀ i j : Fin D.card, i < j → e i ∣ e j := by
      intro i j hij
      rcases Finset.mem_image.mp (he_mem i) with ⟨ni, _, hni⟩
      rcases Finset.mem_image.mp (he_mem j) with ⟨nj, _, hnj⟩
      have hlt : b ni < b nj := by rw [hni, hnj]; exact e.strictMono hij
      have hni_le_nj : ni ≤ nj := by
        by_contra h
        have : nj ≤ ni := by omega
        have := hb_mono this
        omega
      rw [← hni, ← hnj]
      exact hb_dvd hni_le_nj
    have he_pow : ∀ i : Fin D.card, 2 ^ (i : ℕ) ≤ e i := by
      intro ⟨i, hi⟩
      induction i with
      | zero =>
        rcases Finset.mem_image.mp (he_mem ⟨0, hi⟩) with ⟨n0, _, hn0⟩
        have := hb_pos n0
        rw [hn0] at this
        simp only [pow_zero]
        omega
      | succ k ih =>
        have hk : k < D.card := by omega
        have hprev := ih hk
        have hdvd : e ⟨k, hk⟩ ∣ e ⟨k + 1, hi⟩ := he_dvd ⟨k, hk⟩ ⟨k + 1, hi⟩ (by simp)
        have hlt : e ⟨k, hk⟩ < e ⟨k + 1, hi⟩ := e.strictMono (by simp)
        rcases hdvd with ⟨q, hq⟩
        have hmul : 2 * e ⟨k, hk⟩ ≤ e ⟨k + 1, hi⟩ := by
          have hq2 : 2 ≤ q := by nlinarith
          nlinarith
        rw [pow_succ']
        exact le_trans (Nat.mul_le_mul_left 2 hprev) hmul
    have hsum_emb : ∑ d ∈ D, 2 / Real.sqrt (d : ℝ) = ∑ i : Fin D.card, 2 / Real.sqrt (e i : ℝ) := by
      rw [← Finset.sum_image (f := fun d : ℕ => 2 / Real.sqrt (d : ℝ)) (g := e)
        (fun x _ y _ hxy => e.injective hxy)]
      congr 1
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · intro hx
        have hmem : x ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hx
        exact hmem
      · rintro ⟨i, rfl⟩
        exact he_mem i
    have hgeom : ∑ i : Fin D.card, 2 / Real.sqrt (e i : ℝ) ≤ B := by
      have h1 : ∑ i : Fin D.card, 2 / Real.sqrt (e i : ℝ) ≤
          ∑ i : Fin D.card, 2 * r ^ (i : ℕ) := by
        apply Finset.sum_le_sum
        intro i _
        have hpow_r : ((2 : ℝ) ^ (i : ℕ)) ≤ (e i : ℝ) := by exact_mod_cast he_pow i
        have hsqrt_le : Real.sqrt ((2 : ℝ) ^ (i : ℕ)) ≤ Real.sqrt (e i : ℝ) :=
          Real.sqrt_le_sqrt hpow_r
        have hsqrt_pow : Real.sqrt ((2 : ℝ) ^ (i : ℕ)) = (Real.sqrt 2) ^ (i : ℕ) := by
          rw [← Real.sqrt_mul_self (pow_nonneg (Real.sqrt_nonneg 2) (i : ℕ)), ← mul_pow,
              Real.mul_self_sqrt (by norm_num)]
        have hpos_pow : (0 : ℝ) < (Real.sqrt 2) ^ (i : ℕ) :=
          pow_pos (Real.sqrt_pos.mpr (by norm_num)) _
        calc 2 / Real.sqrt (e i : ℝ)
            ≤ 2 / (Real.sqrt 2) ^ (i : ℕ) := by
              apply div_le_div_of_nonneg_left (by norm_num) hpos_pow
              rwa [← hsqrt_pow]
          _ = 2 * r ^ (i : ℕ) := by
              dsimp [r]
              rw [one_div_pow, div_eq_mul_inv, one_div]
      have h2 : ∑ i : Fin D.card, 2 * r ^ (i : ℕ) = 2 * ∑ i ∈ Finset.range D.card, r ^ i := by
        rw [Fin.sum_univ_eq_sum_range (fun i => 2 * r ^ i), ← Finset.mul_sum]
      have h3 : ∑ i ∈ Finset.range D.card, r ^ i ≤ 1 / (1 - r) := by
        rw [geom_sum_eq (ne_of_lt hr_lt_one)]
        have hnum : 1 - r ^ D.card ≤ 1 := by
          have : 0 ≤ r ^ D.card := pow_nonneg hr_nonneg _
          linarith
        have hden : 0 < 1 - r := sub_pos.mpr hr_lt_one
        have heq : (r ^ D.card - 1) / (r - 1) = (1 - r ^ D.card) / (1 - r) := by
          have hne1 : r - 1 ≠ 0 := by linarith
          have hne2 : 1 - r ≠ 0 := by linarith
          field_simp
          ring
        rw [heq]
        exact div_le_div_of_nonneg_right hnum (le_of_lt hden)
      dsimp [B]
      calc ∑ i : Fin D.card, 2 / Real.sqrt (e i : ℝ)
          ≤ 2 * ∑ i ∈ Finset.range D.card, r ^ i := by linarith
        _ ≤ 2 * (1 / (1 - r)) := by linarith
        _ = 2 / (1 - r) := by ring
    linarith
  let F : ℕ → ℝ := fun N => ∑ n ∈ Finset.range N, (1 : ℝ) / b n
  have hF_mono : Monotone F := by
    intro m n hmn
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmn) (fun k _ _ => by positivity)
  have hF_bdd : BddAbove (Set.range F) := ⟨B, by rintro _ ⟨N, rfl⟩; exact hbdd N⟩
  exact ⟨⨆ N, F N, tendsto_atTop_ciSup hF_mono hF_bdd⟩

end Thsis.Unit23

