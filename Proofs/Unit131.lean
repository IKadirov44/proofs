import Statements.PutnamBench.Putnam1980B6

open Set
open PutnamBench

namespace Thsis.Unit131

private lemma powersetCard_insert_succ {α : Type*} [DecidableEq α] (s : Finset α) {a : α}
    (ha : a ∉ s) (r : ℕ) :
    (insert a s).powersetCard (r + 1) =
      s.powersetCard (r + 1) ∪ (s.powersetCard r).image (insert a) := by
  ext t
  simp only [Finset.mem_powersetCard, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro ⟨ht_sub, ht_card⟩
    by_cases hat : a ∈ t
    · right
      refine ⟨t.erase a, ⟨fun x hx => ?_, ?_⟩, Finset.insert_erase hat⟩
      · have hx' := Finset.mem_of_mem_erase hx
        have hne : x ≠ a := (Finset.mem_erase.mp hx).1
        exact (Finset.mem_insert.mp (ht_sub hx')).resolve_left hne
      · have := Finset.card_erase_add_one hat
        omega
    · left
      refine ⟨fun x hx => ?_, ht_card⟩
      have hne : x ≠ a := fun h => hat (h ▸ hx)
      exact (Finset.mem_insert.mp (ht_sub hx)).resolve_left hne
  · rintro (⟨ht_sub, ht_card⟩ | ⟨u, ⟨hu_sub, hu_card⟩, rfl⟩)
    · exact ⟨Finset.Subset.trans ht_sub (Finset.subset_insert a s), ht_card⟩
    · have hau : a ∉ u := fun h => ha (hu_sub h)
      exact ⟨Finset.insert_subset_insert a hu_sub, by rw [Finset.card_insert_of_notMem hau, hu_card]⟩

private lemma sum_powersetCard_insert {R : Type*} [CommRing R] {α : Type*} [DecidableEq α]
    (s : Finset α) {a : α} (ha : a ∉ s) (f : α → R) (r : ℕ) :
    ∑ t ∈ (insert a s).powersetCard (r + 1), (∏ x ∈ t, f x) =
      (∑ t ∈ s.powersetCard (r + 1), (∏ x ∈ t, f x)) +
      f a * ∑ t ∈ s.powersetCard r, (∏ x ∈ t, f x) := by
  rw [powersetCard_insert_succ s ha r]
  have hdisj : Disjoint (s.powersetCard (r + 1)) ((s.powersetCard r).image (insert a)) := by
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    rw [Finset.mem_powersetCard] at ht1
    rw [Finset.mem_image] at ht2
    rcases ht2 with ⟨u, _, rfl⟩
    exact ha (ht1.1 (Finset.mem_insert_self a u))
  rw [Finset.sum_union hdisj]
  congr 1
  have hinj : Set.InjOn (insert a) (s.powersetCard r : Set (Finset α)) := by
    intro u hu v hv heq
    rw [Finset.mem_coe, Finset.mem_powersetCard] at hu hv
    have hau : a ∉ u := fun h => ha (hu.1 h)
    have hav : a ∉ v := fun h => ha (hv.1 h)
    have := congrArg (fun t => Finset.erase t a) heq
    simpa [Finset.erase_insert hau, Finset.erase_insert hav] using this
  rw [Finset.sum_image hinj, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun u hu => ?_)
  rw [Finset.mem_powersetCard] at hu
  have hau : a ∉ u := fun h => ha (hu.1 h)
  rw [Finset.prod_insert hau]

private lemma coeff_prod_one_add_C_mul_X {R : Type*} [CommRing R] {α : Type*} [DecidableEq α]
    (s : Finset α) (f : α → R) (r : ℕ) :
    (∏ a ∈ s, (1 + Polynomial.C (f a) * Polynomial.X)).coeff r =
      ∑ t ∈ s.powersetCard r, ∏ a ∈ t, f a := by
  induction s using Finset.induction_on generalizing r with
  | empty =>
    cases r with
    | zero => simp
    | succ r =>
      simp only [Finset.prod_empty, Polynomial.coeff_one, Nat.add_eq_zero_iff, one_ne_zero,
        and_false, ↓reduceIte]
      rw [Finset.powersetCard_eq_empty.mpr (by simp), Finset.sum_empty]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    cases r with
    | zero =>
      simp only [Polynomial.mul_coeff_zero, Polynomial.coeff_add, Polynomial.coeff_one_zero]
      simpa using ih 0
    | succ r =>
      have hmul : ((1 + Polynomial.C (f a) * Polynomial.X) *
          ∏ x ∈ s, (1 + Polynomial.C (f x) * Polynomial.X)).coeff (r + 1) =
          (∏ x ∈ s, (1 + Polynomial.C (f x) * Polynomial.X)).coeff (r + 1) +
          f a * (∏ x ∈ s, (1 + Polynomial.C (f x) * Polynomial.X)).coeff r := by
        rw [add_mul, one_mul, mul_assoc, Polynomial.coeff_add, Polynomial.coeff_C_mul,
            Polynomial.coeff_X_mul]
      rw [hmul, ih (r + 1), ih r, sum_powersetCard_insert s ha f r]

private lemma sum_powersetCard_Icc_eq (r n : ℕ) (hr : 1 ≤ r) (hrn : r ≤ n) :
    ∑ t ∈ (Finset.Icc 1 n).powersetCard r, (∏ k ∈ t, (1 / (k : ℚ))) =
      ∑ j ∈ Finset.Icc r n, (1 / (j : ℚ)) *
        ∑ t ∈ (Finset.Icc 1 (j - 1)).powersetCard (r - 1), (∏ k ∈ t, (1 / (k : ℚ))) := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hIcc1 : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot1 : n + 1 ∉ Finset.Icc 1 n := by simp only [Finset.mem_Icc]; omega
    have hIcc2 : Finset.Icc r (n + 1) = insert (n + 1) (Finset.Icc r n) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot2 : n + 1 ∉ Finset.Icc r n := by simp only [Finset.mem_Icc]; omega
    rw [hIcc1, hIcc2, Finset.sum_insert hnot2]
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0) with ⟨r', rfl⟩
    have hr' : r' + 1 - 1 = r' := by omega
    rw [sum_powersetCard_insert (Finset.Icc 1 n) hnot1 _ r', hr']
    by_cases hle : r' + 1 ≤ n
    · rw [ih hle]
      simp only [Nat.add_sub_cancel, Nat.succ_eq_add_one]
      ring
    · have heq : n = r' := by omega
      subst heq
      have hemp1 : (Finset.Icc 1 n).powersetCard (n + 1) = ∅ := by
        rw [Finset.powersetCard_eq_empty]
        simp [Nat.card_Icc]
      have hemp2 : Finset.Icc (n + 1) n = ∅ := by
        ext x; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
      rw [hemp1, hemp2, Finset.sum_empty, Finset.sum_empty, zero_add, add_zero]
      simp only [Nat.add_sub_cancel]

private lemma G_formula (G : ℤ × ℤ → ℚ)
    (hG : ∀ d n : ℕ, d ≤ n → (d = 1 → G (d, n) = 1 / (n : ℚ)) ∧
      (d > 1 → G (d, n) = (d / (n : ℚ)) * ∑ i ∈ Finset.Icc d n, G ((d : ℤ) - 1, (i : ℤ) - 1)))
    (d n : ℕ) (hd1 : 1 ≤ d) (hdn : d ≤ n) :
    G (d, n) = ((Nat.factorial d : ℚ) / (n : ℚ)) *
      ∑ t ∈ (Finset.Icc 1 (n - 1)).powersetCard (d - 1), ∏ k ∈ t, (1 / (k : ℚ)) := by
  induction d generalizing n with
  | zero => omega
  | succ d ih =>
    rcases eq_or_lt_of_le hd1 with hd_eq | hd_gt
    · have hd0 : d = 0 := by omega
      subst hd0
      rw [(hG 1 n hdn).1 rfl]
      simp
    · have hd_ge1 : 1 ≤ d := by omega
      rw [(hG (d + 1) n hdn).2 hd_gt]
      have hsum : ∑ i ∈ Finset.Icc (d + 1) n, G ((d + 1 : ℕ) - 1, (i : ℤ) - 1) =
          ∑ j ∈ Finset.Icc d (n - 1), G (d, j) := by
        refine Finset.sum_bij (fun i _ => i - 1) ?_ ?_ ?_ ?_
        · intro i hi
          rw [Finset.mem_Icc] at hi ⊢
          omega
        · intro i₁ hi₁ i₂ hi₂ heq
          rw [Finset.mem_Icc] at hi₁ hi₂
          omega
        · intro j hj
          rw [Finset.mem_Icc] at hj
          refine ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro i hi
          rw [Finset.mem_Icc] at hi
          have h1 : ((d + 1 : ℕ) : ℤ) - 1 = (d : ℕ) := by omega
          have h2 : (i : ℤ) - 1 = ((i - 1 : ℕ) : ℤ) := by omega
          rw [h1, h2]
      rw [hsum]
      have hterm : ∑ j ∈ Finset.Icc d (n - 1), G (d, j) =
          (Nat.factorial d : ℚ) * ∑ j ∈ Finset.Icc d (n - 1), (1 / (j : ℚ)) *
            ∑ t ∈ (Finset.Icc 1 (j - 1)).powersetCard (d - 1), ∏ k ∈ t, (1 / (k : ℚ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j hj => ?_)
        rw [Finset.mem_Icc] at hj
        rw [ih j hd_ge1 hj.1]
        ring
      rw [hterm, ← sum_powersetCard_Icc_eq d (n - 1) hd_ge1 (by omega)]
      simp only [Nat.add_sub_cancel, Nat.factorial_succ]
      push_cast
      ring

private lemma zmod_sum_powersetCard_inv_eq_zero (p : ℕ) [Fact (Nat.Prime p)] (r : ℕ)
    (hr1 : 1 ≤ r) (hr2 : r ≤ p - 2) :
    (∑ t ∈ (Finset.Icc 1 (p - 1)).powersetCard r, ∏ k ∈ t, ((k : ZMod p)⁻¹)) = 0 := by
  have hp2 : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
  have hp_odd : 2 < p := by omega
  let s : Finset (ZMod p) := Finset.univ.erase 0
  let P : Polynomial (ZMod p) := ∏ a ∈ s, (Polynomial.X + Polynomial.C a)
  let Q : Polynomial (ZMod p) := Polynomial.X ^ (p - 1) - 1
  have hP_monic : P.Monic := Polynomial.monic_prod_of_monic _ _ (fun a _ => Polynomial.monic_X_add_C a)
  have hQ_monic : Q.Monic := Polynomial.monic_X_pow_sub_C _ (by omega)
  have hP_deg : P.natDegree = p - 1 := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun a _ => Polynomial.monic_X_add_C a)]
    simp only [Polynomial.natDegree_X_add_C, Finset.sum_const, smul_eq_mul, mul_one,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card, s]
  have hQ_deg : Q.natDegree = p - 1 := Polynomial.natDegree_X_pow_sub_C
  have hdvd : P ∣ Q := by
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · intro a _ b _ hab
      refine ⟨-Polynomial.C ((b - a)⁻¹), Polynomial.C ((b - a)⁻¹), ?_⟩
      have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
      calc -Polynomial.C ((b - a)⁻¹) * (Polynomial.X + Polynomial.C a) +
            Polynomial.C ((b - a)⁻¹) * (Polynomial.X + Polynomial.C b)
          = Polynomial.C ((b - a)⁻¹ * (b - a)) := by
            rw [map_mul, map_sub]; ring
        _ = 1 := by rw [inv_mul_cancel₀ hba, map_one]
    · intro a ha
      rw [Finset.mem_erase] at ha
      rw [show Polynomial.X + Polynomial.C a = Polynomial.X - Polynomial.C (-a) by
            rw [map_neg, sub_neg_eq_add],
          Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow,
          Polynomial.eval_X, Polynomial.eval_one]
      have hneg_ne : (-a : ZMod p) ≠ 0 := neg_ne_zero.mpr ha.1
      have hpow : (-a : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hneg_ne
      rw [hpow, sub_self]
  have hPQ : P = Q := by
    rcases hdvd with ⟨R, hR⟩
    have hR0 : R ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hR
      exact hQ_monic.ne_zero hR
    have hdeg : Q.natDegree = P.natDegree + R.natDegree := by
      rw [hR, hP_monic.natDegree_mul' hR0]
    have hRdeg : R.natDegree = 0 := by omega
    have hR_eq_C : R = Polynomial.C (R.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hRdeg
    have hlc : Q.leadingCoeff = P.leadingCoeff * R.leadingCoeff := by
      rw [hR, Polynomial.leadingCoeff_mul]
    rw [hQ_monic.leadingCoeff, hP_monic.leadingCoeff, one_mul] at hlc
    rw [hR_eq_C, Polynomial.leadingCoeff_C] at hlc
    rw [hR_eq_C, ← hlc, map_one, mul_one] at hR
    exact hR.symm
  have hprod_eq : P = Polynomial.C (∏ a ∈ s, a) *
      ∏ a ∈ s, (1 + Polynomial.C a⁻¹ * Polynomial.X) := by
    rw [map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun a ha => ?_)
    have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
    rw [mul_add, mul_one, ← mul_assoc, ← map_mul, mul_inv_cancel₀ ha0, map_one, one_mul]
    ring
  have hcoeff0 : P.coeff r = 0 := by
    rw [hPQ]
    dsimp only [Q]
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_one]
    have hr_ne1 : r ≠ p - 1 := by omega
    have hr_ne0 : r ≠ 0 := by omega
    simp [hr_ne1, hr_ne0]
  rw [hprod_eq, Polynomial.coeff_C_mul] at hcoeff0
  have hprod_ne0 : (∏ a ∈ s, a) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun a ha => (Finset.mem_erase.mp ha).1)
  have hcoeff_s : (∏ a ∈ s, (1 + Polynomial.C a⁻¹ * Polynomial.X)).coeff r = 0 :=
    (mul_eq_zero.mp hcoeff0).resolve_left hprod_ne0
  have hbij : ∏ k ∈ Finset.Icc 1 (p - 1), (1 + Polynomial.C ((k : ZMod p)⁻¹) * Polynomial.X) =
      ∏ a ∈ s, (1 + Polynomial.C a⁻¹ * Polynomial.X) := by
    refine Finset.prod_bij (fun k _ => (k : ZMod p)) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_Icc] at hk
      rw [Finset.mem_erase]
      refine ⟨?_, Finset.mem_univ _⟩
      intro h0
      have hdvd_k : p ∣ k := (ZMod.natCast_eq_zero_iff k p).mp h0
      have : p ≤ k := Nat.le_of_dvd hk.1 hdvd_k
      omega
    · intro k₁ hk₁ k₂ hk₂ heq
      rw [Finset.mem_Icc] at hk₁ hk₂
      have hmod : k₁ % p = k₂ % p := by
        have := congrArg ZMod.val heq
        simpa [ZMod.val_natCast] using this
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
      exact hmod
    · intro a ha
      rw [Finset.mem_erase] at ha
      have ha_pos : 0 < a.val := Nat.pos_of_ne_zero (fun h => ha.1 (by
        rw [← ZMod.natCast_zmod_val a, h, Nat.cast_zero]))
      have ha_lt : a.val < p := ZMod.val_lt a
      refine ⟨a.val, Finset.mem_Icc.mpr ⟨ha_pos, by omega⟩, ZMod.natCast_zmod_val a⟩
    · intro k _; rfl
  rw [← hbij, coeff_prod_one_add_C_mul_X] at hcoeff_s
  exact hcoeff_s

/-- Unit 131: PutnamBench.putnam_1980_b6 (Putnam 1980 B6). Prove exactly this statement; do not change it. -/
theorem proof (G : ℤ × ℤ → ℚ)
(hG : ∀ d n : ℕ, d ≤ n → (d = 1 → G (d, n) = 1/(n : ℚ)) ∧ (d > 1 → G (d, n) = (d/(n : ℚ))*∑ i ∈ Finset.Icc d n, G ((d : ℤ) - 1, (i : ℤ) - 1)))
: ∀ d p : ℕ, 1 < d ∧ d ≤ p ∧ Prime p → ¬p ∣ (G (d, p)).den := by
  intro d p ⟨hd1, hdp, hp⟩
  have hp_prime : Nat.Prime p := Nat.prime_iff.mpr hp
  have : Fact (Nat.Prime p) := ⟨hp_prime⟩
  have hp_ne0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp_prime.ne_zero
  have hG_eq := G_formula G hG d p (by omega) hdp
  rcases eq_or_lt_of_le hdp with hd_eq | hdp_lt
  · rw [hd_eq] at hG_eq ⊢
    have hcard : (Finset.Icc 1 (p - 1)).card = p - 1 := by simp [Nat.card_Icc]
    have hpow : (Finset.Icc 1 (p - 1)).powersetCard (p - 1) = {Finset.Icc 1 (p - 1)} := by
      rw [show (Finset.Icc 1 (p - 1)).powersetCard (p - 1) =
        (Finset.Icc 1 (p - 1)).powersetCard (Finset.Icc 1 (p - 1)).card by rw [hcard]]
      exact Finset.powersetCard_self _
    rw [hpow, Finset.sum_singleton] at hG_eq
    have hprod_fact : ∏ k ∈ Finset.Icc 1 (p - 1), (k : ℚ) = (Nat.factorial (p - 1) : ℚ) := by
      clear hG_eq
      induction p - 1 with
      | zero => simp
      | succ m ih =>
        have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : m + 1 ∉ Finset.Icc 1 m := by simp only [Finset.mem_Icc]; omega
        rw [hIcc, Finset.prod_insert hnot, ih, Nat.factorial_succ]
        push_cast; ring
    have hprod_inv : ∏ k ∈ Finset.Icc 1 (p - 1), (1 / (k : ℚ)) = 1 / (Nat.factorial (p - 1) : ℚ) := by
      simp_rw [one_div]
      rw [Finset.prod_inv_distrib, hprod_fact]
    rw [hprod_inv] at hG_eq
    have hfact_p : (Nat.factorial p : ℚ) = (p : ℚ) * (Nat.factorial (p - 1) : ℚ) := by
      have hp1 : p = (p - 1) + 1 := by omega
      conv_lhs => rw [hp1, Nat.factorial_succ]
      push_cast
      have h1 : ((p - 1 : ℕ) : ℚ) + 1 = (p : ℚ) := by exact_mod_cast hp1.symm
      rw [h1]
    have hfact_ne : (Nat.factorial (p - 1) : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (p - 1)
    have hG1 : G (p, p) = 1 := by
      rw [hG_eq, hfact_p]
      field_simp [hp_ne0, hfact_ne]
    rw [hG1]
    simp [hp_prime.ne_one]
  · let D : ℕ := Nat.factorial (p - 1)
    have hD_pos : 0 < D := Nat.factorial_pos (p - 1)
    have hD_prod : (D : ℚ) = ∏ k ∈ Finset.Icc 1 (p - 1), (k : ℚ) := by
      dsimp only [D]
      induction p - 1 with
      | zero => simp
      | succ m ih =>
        have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : m + 1 ∉ Finset.Icc 1 m := by simp only [Finset.mem_Icc]; omega
        rw [hIcc, Finset.prod_insert hnot, ← ih, Nat.factorial_succ]
        push_cast; ring
    have hterm_nat : ∀ t ∈ (Finset.Icc 1 (p - 1)).powersetCard (d - 1),
        (∏ k ∈ t, (k : ℕ)) ∣ D := by
      intro t ht
      rw [Finset.mem_powersetCard] at ht
      have hD_nat : D = ∏ k ∈ Finset.Icc 1 (p - 1), k := by
        have : ((D : ℕ) : ℚ) = ((∏ k ∈ Finset.Icc 1 (p - 1), k : ℕ) : ℚ) := by
          push_cast; exact hD_prod
        exact Nat.cast_injective this
      rw [hD_nat]
      exact Finset.prod_dvd_prod_of_subset t (Finset.Icc 1 (p - 1)) id ht.1
    let N : ℕ := ∑ t ∈ (Finset.Icc 1 (p - 1)).powersetCard (d - 1),
      D / (∏ k ∈ t, k)
    have hN_eq : (N : ℚ) = (D : ℚ) *
        ∑ t ∈ (Finset.Icc 1 (p - 1)).powersetCard (d - 1), ∏ k ∈ t, (1 / (k : ℚ)) := by
      rw [Finset.mul_sum]
      dsimp only [N]
      push_cast
      refine Finset.sum_congr rfl (fun t ht => ?_)
      have hdvd := hterm_nat t ht
      have hprod_ne : (∏ k ∈ t, (k : ℚ)) ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]
        intro k hk
        have hk_mem := (Finset.mem_powersetCard.mp ht).1 hk
        rw [Finset.mem_Icc] at hk_mem
        exact_mod_cast (by omega : k ≠ 0)
      have hdiv_cast : ((D / ∏ k ∈ t, k : ℕ) : ℚ) = (D : ℚ) / ∏ k ∈ t, (k : ℚ) := by
        have h1 : ((D / ∏ k ∈ t, k : ℕ) : ℚ) * ((∏ k ∈ t, k : ℕ) : ℚ) = (D : ℚ) := by
          exact_mod_cast Nat.div_mul_cancel hdvd
        push_cast at h1
        exact eq_div_of_mul_eq hprod_ne h1
      rw [hdiv_cast]
      simp_rw [one_div]
      rw [Finset.prod_inv_distrib, ← div_eq_mul_inv]
    have hN_zmod : (N : ZMod p) = 0 := by
      have h0 := zmod_sum_powersetCard_inv_eq_zero p (d - 1) (by omega) (by omega)
      have hcast : (N : ZMod p) = (D : ZMod p) *
          ∑ t ∈ (Finset.Icc 1 (p - 1)).powersetCard (d - 1), ∏ k ∈ t, ((k : ZMod p)⁻¹) := by
        dsimp only [N]
        push_cast
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun t ht => ?_)
        have hdvd := hterm_nat t ht
        have hprod_ne : (∏ k ∈ t, (k : ZMod p)) ≠ 0 := by
          rw [Finset.prod_ne_zero_iff]
          intro k hk
          have hk_mem := (Finset.mem_powersetCard.mp ht).1 hk
          rw [Finset.mem_Icc] at hk_mem
          intro h0'
          have : p ∣ k := (ZMod.natCast_eq_zero_iff k p).mp h0'
          have : p ≤ k := Nat.le_of_dvd hk_mem.1 this
          omega
        have h1 : ((D / ∏ k ∈ t, k : ℕ) : ZMod p) * (∏ k ∈ t, (k : ZMod p)) = (D : ZMod p) := by
          have h1' : (((D / ∏ k ∈ t, k) * (∏ k ∈ t, k) : ℕ) : ZMod p) = (D : ZMod p) :=
            congrArg Nat.cast (Nat.div_mul_cancel hdvd)
          push_cast at h1'
          exact h1'
        have hinv : ((D / ∏ k ∈ t, k : ℕ) : ZMod p) = (D : ZMod p) * (∏ k ∈ t, (k : ZMod p))⁻¹ := by
          calc ((D / ∏ k ∈ t, k : ℕ) : ZMod p)
              = ((D / ∏ k ∈ t, k : ℕ) : ZMod p) * (∏ k ∈ t, (k : ZMod p)) * (∏ k ∈ t, (k : ZMod p))⁻¹ := by
                rw [mul_assoc, mul_inv_cancel₀ hprod_ne, mul_one]
            _ = (D : ZMod p) * (∏ k ∈ t, (k : ZMod p))⁻¹ := by rw [h1]
        rw [hinv, Finset.prod_inv_distrib]
      rw [hcast, h0, mul_zero]
    have hp_dvd_N : p ∣ N := (ZMod.natCast_eq_zero_iff N p).mp hN_zmod
    rcases hp_dvd_N with ⟨K, hK⟩
    have hD_ne : (D : ℚ) ≠ 0 := by exact_mod_cast hD_pos.ne'
    have hG_div : G (d, p) = ((Nat.factorial d * K : ℕ) : ℚ) / (D : ℚ) := by
      rw [hG_eq]
      have hE : (∑ t ∈ (Finset.Icc 1 (p - 1)).powersetCard (d - 1), ∏ k ∈ t, (1 / (k : ℚ))) =
          ((p * K : ℕ) : ℚ) / (D : ℚ) := by
        rw [← hK, hN_eq]
        field_simp [hD_ne]
      rw [hE]
      push_cast
      field_simp [hp_ne0, hD_ne]
    have hden_dvd : (G (d, p)).den ∣ D := by
      rw [hG_div]
      have hdivInt : ((Nat.factorial d * K : ℕ) : ℚ) / (D : ℚ) =
          Rat.divInt (Nat.factorial d * K : ℤ) (D : ℤ) := by
        rw [Rat.divInt_eq_div]
        push_cast; rfl
      rw [hdivInt]
      have := Rat.den_dvd (Nat.factorial d * K : ℤ) (D : ℤ)
      exact Int.natCast_dvd_natCast.mp this
    intro hp_dvd_den
    have hp_dvd_D : p ∣ D := dvd_trans hp_dvd_den hden_dvd
    rw [hp_prime.dvd_factorial] at hp_dvd_D
    omega

end Thsis.Unit131
