import Statements.PutnamBench.Putnam1976B6

open Polynomial Filter Topology ProbabilityTheory MeasureTheory
open PutnamBench

namespace Thsis.Unit112

private lemma exists_two_pow_mul_odd (N : ℕ) (hN : N ≠ 0) :
    ∃ a M : ℕ, Odd M ∧ N = 2 ^ a * M := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    rcases Nat.even_or_odd N with ⟨k, hk⟩ | hodd
    · have hk_eq : N = 2 * k := by omega
      have hk0 : k ≠ 0 := by omega
      have hk_lt : k < N := by omega
      obtain ⟨a, M, hM, hk_eq2⟩ := ih k hk_lt hk0
      refine ⟨a + 1, M, hM, ?_⟩
      rw [hk_eq, hk_eq2]
      ring
    · exact ⟨0, N, hodd, by ring⟩

private lemma even_card_of_involution_no_fixed {s : Finset ℕ} {f : ℕ → ℕ}
    (hmem : ∀ x ∈ s, f x ∈ s)
    (hinv : ∀ x ∈ s, f (f x) = x)
    (hnofix : ∀ x ∈ s, f x ≠ x) :
    Even s.card := by
  suffices h : ∀ n : ℕ, ∀ s : Finset ℕ, s.card = n →
      (∀ x ∈ s, f x ∈ s) → (∀ x ∈ s, f (f x) = x) → (∀ x ∈ s, f x ≠ x) → Even s.card by
    exact h s.card s rfl hmem hinv hnofix
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro s hcard hmem hinv hnofix
    rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    · have hfx : f x ∈ s := hmem x hx
      have hne : f x ≠ x := hnofix x hx
      let s' := (s.erase x).erase (f x)
      have hfx_in : f x ∈ s.erase x := Finset.mem_erase.mpr ⟨hne, hfx⟩
      have hcard' : s'.card + 2 = s.card := by
        have h1 : (s.erase x).card + 1 = s.card := Finset.card_erase_add_one hx
        have h2 : s'.card + 1 = (s.erase x).card := Finset.card_erase_add_one hfx_in
        omega
      have hmem' : ∀ y ∈ s', f y ∈ s' := by
        intro y hy
        have hy1 : y ≠ f x := (Finset.mem_erase.mp hy).1
        have hy2 : y ∈ s.erase x := (Finset.mem_erase.mp hy).2
        have hy3 : y ≠ x := (Finset.mem_erase.mp hy2).1
        have hy4 : y ∈ s := (Finset.mem_erase.mp hy2).2
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hmem y hy4⟩⟩
        · intro hfy
          have := congrArg f hfy
          rw [hinv y hy4, hinv x hx] at this
          exact hy3 this
        · intro hfy
          have := congrArg f hfy
          rw [hinv y hy4] at this
          exact hy1 this
      have hinv' : ∀ y ∈ s', f (f y) = y := fun y hy =>
        hinv y (Finset.erase_subset _ _ (Finset.erase_subset _ _ hy))
      have hnofix' : ∀ y ∈ s', f y ≠ y := fun y hy =>
        hnofix y (Finset.erase_subset _ _ (Finset.erase_subset _ _ hy))
      have heven' : Even s'.card := ih s'.card (by omega) s' rfl hmem' hinv' hnofix'
      rw [← hcard']
      exact heven'.add ⟨1, rfl⟩

private lemma isSquare_of_odd_sum_divisors {M : ℕ} (hM_odd : Odd M)
    (hsum_odd : Odd (∑ d ∈ M.divisors, d)) : IsSquare M := by
  by_contra hnsq
  have hM0 : M ≠ 0 := by rintro rfl; simp at hM_odd
  have heven_card : Even M.divisors.card := by
    refine even_card_of_involution_no_fixed (f := fun d => M / d) ?_ ?_ ?_
    · intro d hd
      rw [Nat.mem_divisors] at hd ⊢
      exact ⟨Nat.div_dvd_of_dvd hd.1, hM0⟩
    · intro d hd
      rw [Nat.mem_divisors] at hd
      exact Nat.div_div_self hd.1 hM0
    · intro d hd heq
      rw [Nat.mem_divisors] at hd
      apply hnsq
      refine ⟨d, ?_⟩
      calc M = d * (M / d) := (Nat.mul_div_cancel' hd.1).symm
        _ = d * d := by rw [heq]
  have hzmod : ((∑ d ∈ M.divisors, d : ℕ) : ZMod 2) = 0 := by
    push_cast
    have h2 : (2 : ZMod 2) = 0 := rfl
    have h1 : ∀ d ∈ M.divisors, (d : ZMod 2) = 1 := by
      intro d hd
      rw [Nat.mem_divisors] at hd
      have hd_odd : Odd d := hM_odd.of_dvd_nat hd.1
      rcases hd_odd with ⟨k, rfl⟩
      push_cast
      simp [h2]
    rw [Finset.sum_congr rfl h1]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    rcases heven_card with ⟨k, hk⟩
    rw [hk]
    push_cast
    linear_combination (k : ZMod 2) * h2
  rcases hsum_odd with ⟨k, hk⟩
  rw [hk] at hzmod
  push_cast at hzmod
  have h2 : (2 : ZMod 2) = 0 := rfl
  have h10 : (1 : ZMod 2) = 0 := by linear_combination hzmod - (k : ZMod 2) * h2
  exact one_ne_zero h10

private lemma exists_prime_mod4_eq3 {k : ℕ} (hk : k % 4 = 3) :
    ∃ q : ℕ, Nat.Prime q ∧ q ∣ k ∧ q % 4 = 3 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    have hk2 : 2 ≤ k := by omega
    by_cases hp : Nat.Prime k
    · exact ⟨k, hp, dvd_rfl, hk⟩
    · let p := k.minFac
      have hp_prime : Nat.Prime p := Nat.minFac_prime (by omega)
      have hp_dvd : p ∣ k := Nat.minFac_dvd k
      have hp_odd : Odd p := by
        refine hp_prime.odd_of_ne_two ?_
        intro hp2
        rw [hp2] at hp_dvd
        omega
      have hp_mod : p % 4 = 1 ∨ p % 4 = 3 := by
        rcases hp_odd with ⟨t, ht⟩
        omega
      rcases hp_mod with hp1 | hp3
      · have hkp_lt : k / p < k := Nat.div_lt_self (by omega) hp_prime.one_lt
        have hkp_mod : (k / p) % 4 = 3 := by
          have hmul : p * (k / p) = k := Nat.mul_div_cancel' hp_dvd
          have : (p * (k / p)) % 4 = 3 := by rw [hmul, hk]
          rw [Nat.mul_mod, hp1, one_mul, Nat.mod_mod] at this
          exact this
        obtain ⟨q, hq_prime, hq_dvd, hq_mod⟩ := ih (k / p) hkp_lt hkp_mod
        exact ⟨q, hq_prime, dvd_trans hq_dvd (Nat.div_dvd_of_dvd hp_dvd), hq_mod⟩
      · exact ⟨p, hp_prime, hp_dvd, hp3⟩

private lemma sum_divisors_two_pow (a : ℕ) :
    ∑ d ∈ (2 ^ a).divisors, d = 2 ^ (a + 1) - 1 := by
  rw [Nat.divisors_prime_pow Nat.prime_two a, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : 1 ≤ 2 ^ (a + 1) := Nat.one_le_pow _ _ (by norm_num)
    omega

private lemma sum_divisors_mul_coprime {a b : ℕ} (hab : Nat.Coprime a b) :
    ∑ d ∈ (a * b).divisors, d = (∑ x ∈ a.divisors, x) * (∑ y ∈ b.divisors, y) := by
  rw [← ArithmeticFunction.sigma_one_apply, ← ArithmeticFunction.sigma_one_apply,
      ← ArithmeticFunction.sigma_one_apply]
  exact ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hab

/-- Unit 112: PutnamBench.putnam_1976_b6 (Putnam 1976 B6). Prove exactly this statement; do not change it. -/
theorem proof (σ : ℕ → ℤ)
(hσ : σ = fun N : ℕ => ∑ d ∈ Nat.divisors N, (d : ℤ))
(quasiperfect : ℕ → Prop)
(quasiperfect_def : ∀ N, quasiperfect N ↔ σ N = 2*N + 1)
: ∀ N : ℕ, quasiperfect N → ∃ m : ℤ, Odd m ∧ m^2 = N := by
  intro N hN
  rw [quasiperfect_def, hσ] at hN
  have hN0 : N ≠ 0 := by
    rintro rfl
    simp at hN
  obtain ⟨a, M, hM_odd, rfl⟩ := exists_two_pow_mul_odd N hN0
  have hcop : Nat.Coprime (2 ^ a) M := (Nat.coprime_two_left.mpr hM_odd).pow_left a
  have hnat : ∑ d ∈ (2 ^ a * M).divisors, d = (2 ^ (a + 1) - 1) * ∑ y ∈ M.divisors, y := by
    rw [sum_divisors_mul_coprime hcop, sum_divisors_two_pow]
  have hsum_eq : (∑ d ∈ (2 ^ a * M).divisors, (d : ℤ)) =
      ((2 ^ (a + 1) - 1 : ℕ) : ℤ) * (∑ y ∈ M.divisors, (y : ℤ)) := by
    have hnat' : ((∑ d ∈ (2 ^ a * M).divisors, d : ℕ) : ℤ) =
        (((2 ^ (a + 1) - 1) * ∑ y ∈ M.divisors, y : ℕ) : ℤ) := congrArg Nat.cast hnat
    push_cast at hnat'
    exact hnat'
  have hσ_nat : ∑ d ∈ (2 ^ a * M).divisors, d = 2 * (2 ^ a * M) + 1 := by
    have hcast : ((∑ d ∈ (2 ^ a * M).divisors, d : ℕ) : ℤ) = ((2 * (2 ^ a * M) + 1 : ℕ) : ℤ) := by
      push_cast
      exact hN
    exact Nat.cast_injective hcast
  have hprod_odd : Odd ((2 ^ (a + 1) - 1) * ∑ y ∈ M.divisors, y) := by
    rw [← hnat, hσ_nat]
    exact ⟨2 ^ a * M, rfl⟩
  have hM_sum_odd : Odd (∑ y ∈ M.divisors, y) := by
    rcases hprod_odd with ⟨t, ht⟩
    by_contra heven
    rw [Nat.not_odd_iff_even] at heven
    rcases heven with ⟨u, hu⟩
    rw [hu] at ht
    have h2 : (2 ^ (a + 1) - 1) * (u + u) = 2 * ((2 ^ (a + 1) - 1) * u) := by ring
    rw [h2] at ht
    omega
  obtain ⟨m, hm⟩ := isSquare_of_odd_sum_divisors hM_odd hM_sum_odd
  have hm_eq : M = m ^ 2 := by rw [hm, sq]
  have hm_odd : Odd m := by
    by_contra heven
    rw [Nat.not_odd_iff_even] at heven
    have hMeven : Even M := by
      rw [hm_eq]
      exact heven.pow_of_ne_zero (by norm_num)
    exact (Nat.not_even_iff_odd.mpr hM_odd) hMeven
  have ha0 : a = 0 := by
    by_contra ha_ne
    have ha_pos : 1 ≤ a := Nat.pos_of_ne_zero ha_ne
    have hpow4 : 4 ∣ 2 ^ (a + 1) := by
      have : a + 1 = (a - 1) + 2 := by omega
      rw [this, pow_add]
      exact dvd_mul_left 4 _
    have hk_mod : (2 ^ (a + 1) - 1) % 4 = 3 := by
      rcases hpow4 with ⟨t, ht⟩
      have ht_pos : 1 ≤ t := by
        by_contra ht0
        have : t = 0 := by omega
        rw [this, mul_zero] at ht
        exact (pow_ne_zero (a + 1) (by norm_num)) ht
      omega
    obtain ⟨q, hq_prime, hq_dvd, hq_mod⟩ := exists_prime_mod4_eq3 hk_mod
    have hq_dvd_lhs : ((q : ℤ) ∣ (∑ d ∈ (2 ^ a * M).divisors, (d : ℤ))) := by
      rw [hsum_eq]
      exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hq_dvd) _
    have hq_dvd_rhs : (q : ℤ) ∣ 2 * ((2 ^ a * M : ℕ) : ℤ) + 1 := by
      rwa [← hN]
    have hq_dvd_pow : (q : ℤ) ∣ ((2 ^ (a + 1) - 1 : ℕ) : ℤ) :=
      Int.natCast_dvd_natCast.mpr hq_dvd
    have h1_le : 1 ≤ 2 ^ (a + 1) := Nat.one_le_pow _ _ (by norm_num)
    have hrel : (2 * ((2 ^ a * M : ℕ) : ℤ) + 1) =
        ((2 ^ (a + 1) - 1 : ℕ) : ℤ) * (M : ℤ) + ((M : ℤ) + 1) := by
      push_cast [h1_le]
      ring
    have hq_dvd_M1 : (q : ℤ) ∣ (M : ℤ) + 1 := by
      rw [hrel] at hq_dvd_rhs
      exact (dvd_add_right (dvd_mul_of_dvd_left hq_dvd_pow _)).mp hq_dvd_rhs
    have hq_dvd_nat : q ∣ m ^ 2 + 1 := by
      rw [← hm_eq]
      exact Int.natCast_dvd_natCast.mp (by exact_mod_cast hq_dvd_M1)
    have : Fact (Nat.Prime q) := ⟨hq_prime⟩
    have hsq : IsSquare (-1 : ZMod q) := by
      refine ⟨(m : ZMod q), ?_⟩
      have hz : ((m ^ 2 + 1 : ℕ) : ZMod q) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr hq_dvd_nat
      push_cast at hz
      linear_combination -hz
    rw [ZMod.exists_sq_eq_neg_one_iff] at hsq
    exact hsq hq_mod
  subst ha0
  rcases hm_odd with ⟨t, rfl⟩
  refine ⟨2 * (t : ℤ) + 1, ⟨t, by ring⟩, ?_⟩
  push_cast [hm_eq]
  ring

end Thsis.Unit112
