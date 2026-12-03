import Statements.PutnamBench.Putnam1983A3

open PutnamBench

namespace Thsis.Unit136

private lemma sub_one_mul_sum_succ_mul_pow {R : Type*} [CommRing R] (x : R) (m : ℕ) :
    (x - 1) * ∑ i ∈ Finset.range m, ((i : R) + 1) * x ^ i =
      (m : R) * x ^ m - ∑ i ∈ Finset.range m, x ^ i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

private lemma two_mul_sum_succ_range (m : ℕ) :
    2 * ∑ i ∈ Finset.range m, (i + 1) = m * (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

/-- Unit 136: PutnamBench.putnam_1983_a3 (Putnam 1983 A3). Prove exactly this statement; do not change it. -/
theorem proof (p : ℕ)
(F : ℕ → ℕ)
(poddprime : Odd p ∧ p.Prime)
(hF : ∀ n : ℕ, F n = ∑ i ∈ Finset.range (p - 1), (i + 1) * n ^ i)
: ∀ a ∈ Finset.Icc 1 p, ∀ b ∈ Finset.Icc 1 p, a ≠ b → ¬(F a ≡ F b [MOD p]) := by
  rcases poddprime with ⟨hp_odd, hp_prime⟩
  have : Fact (Nat.Prime p) := ⟨hp_prime⟩
  have hp2 : 2 ≤ p := hp_prime.two_le
  have hp3 : 3 ≤ p := by
    rcases hp_odd with ⟨k, rfl⟩
    omega
  have hF1 : (F 1 : ZMod p) = 0 := by
    rw [hF 1]
    simp only [one_pow, mul_one]
    have h2 : 2 * ∑ i ∈ Finset.range (p - 1), (i + 1) = (p - 1) * p := by
      have := two_mul_sum_succ_range (p - 1)
      rwa [show p - 1 + 1 = p by omega] at this
    have hdvd2 : p ∣ 2 * ∑ i ∈ Finset.range (p - 1), (i + 1) := ⟨p - 1, by linarith⟩
    have hcop : Nat.Coprime p 2 := hp_prime.coprime_iff_not_dvd.mpr (by
      intro h
      have : p ≤ 2 := Nat.le_of_dvd (by norm_num) h
      omega)
    have hdvd : p ∣ ∑ i ∈ Finset.range (p - 1), (i + 1) := hcop.dvd_of_dvd_mul_left hdvd2
    exact (ZMod.natCast_eq_zero_iff _ p).mpr hdvd
  have hF_ne1 : ∀ a ∈ Finset.Icc 2 p, ((a : ZMod p) - 1) * (F a : ZMod p) = -1 := by
    intro a ha
    rw [Finset.mem_Icc] at ha
    rw [hF a]
    by_cases hap : a = p
    · rw [hap]
      have h0 : (p : ZMod p) = 0 := ZMod.natCast_self p
      have hsum : (∑ i ∈ Finset.range (p - 1), ((i + 1 : ℕ) : ZMod p) * (p : ZMod p) ^ i) = 1 := by
        have hsplit : Finset.range (p - 1) = insert 0 (Finset.Ico 1 (p - 1)) := by
          ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
        have hnot : 0 ∉ Finset.Ico 1 (p - 1) := by simp
        rw [hsplit, Finset.sum_insert hnot]
        have hrest : ∑ i ∈ Finset.Ico 1 (p - 1), ((i + 1 : ℕ) : ZMod p) * (p : ZMod p) ^ i = 0 := by
          refine Finset.sum_eq_zero (fun i hi => ?_)
          have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
          rw [h0, zero_pow (by omega : i ≠ 0), mul_zero]
        rw [hrest, add_zero]
        simp
      push_cast
      push_cast at hsum
      rw [hsum, h0]
      ring
    · have ha_lt : a < p := lt_of_le_of_ne ha.2 hap
      have ha_ne0 : (a : ZMod p) ≠ 0 := by
        intro h0
        have : p ∣ a := (ZMod.natCast_eq_zero_iff a p).mp h0
        have : p ≤ a := Nat.le_of_dvd (by omega) this
        omega
      have ha_ne1 : (a : ZMod p) ≠ 1 := by
        intro h1
        have hmod : a % p = 1 := by
          have := congrArg ZMod.val h1
          simpa [ZMod.val_natCast, ZMod.val_one] using this
        rw [Nat.mod_eq_of_lt ha_lt] at hmod
        omega
      have hpow : (a : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one ha_ne0
      have hgeom : ∑ i ∈ Finset.range (p - 1), (a : ZMod p) ^ i = 0 := by
        have hmul : (∑ i ∈ Finset.range (p - 1), (a : ZMod p) ^ i) * ((a : ZMod p) - 1) =
            (a : ZMod p) ^ (p - 1) - 1 := geom_sum_mul (a : ZMod p) (p - 1)
        rw [hpow, sub_self] at hmul
        exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr ha_ne1)
      push_cast
      rw [sub_one_mul_sum_succ_mul_pow (a : ZMod p) (p - 1), hpow, hgeom, sub_zero, mul_one]
      have hp1 : ((p - 1 : ℕ) : ZMod p) = -1 := by
        have h : (p - 1) + 1 = p := by omega
        have hc : (((p - 1) + 1 : ℕ) : ZMod p) = (p : ZMod p) := congrArg Nat.cast h
        push_cast at hc
        rw [ZMod.natCast_self] at hc
        exact eq_neg_of_add_eq_zero_left hc
      exact hp1
  intro a ha b hb hab hmod
  rw [Finset.mem_Icc] at ha hb
  have hz : (F a : ZMod p) = (F b : ZMod p) := (ZMod.natCast_eq_natCast_iff (F a) (F b) p).mpr hmod
  by_cases ha1 : a = 1
  · subst ha1
    have hb2 : b ∈ Finset.Icc 2 p := Finset.mem_Icc.mpr ⟨by omega, hb.2⟩
    have hFb := hF_ne1 b hb2
    rw [← hz, hF1, mul_zero] at hFb
    exact zero_ne_one (by linear_combination -hFb)
  · by_cases hb1 : b = 1
    · subst hb1
      have ha2 : a ∈ Finset.Icc 2 p := Finset.mem_Icc.mpr ⟨by omega, ha.2⟩
      have hFa := hF_ne1 a ha2
      rw [hz, hF1, mul_zero] at hFa
      exact zero_ne_one (by linear_combination -hFa)
    · have ha2 : a ∈ Finset.Icc 2 p := Finset.mem_Icc.mpr ⟨by omega, ha.2⟩
      have hb2 : b ∈ Finset.Icc 2 p := Finset.mem_Icc.mpr ⟨by omega, hb.2⟩
      have hFa := hF_ne1 a ha2
      have hFb := hF_ne1 b hb2
      have hFa_ne0 : (F a : ZMod p) ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hFa
        exact zero_ne_one (by linear_combination -hFa)
      have heq : ((a : ZMod p) - 1) * (F a : ZMod p) = ((b : ZMod p) - 1) * (F a : ZMod p) := by
        rw [hFa, ← hFb, hz]
      have hsub : (a : ZMod p) - 1 = (b : ZMod p) - 1 := mul_right_cancel₀ hFa_ne0 heq
      have hab_zmod : (a : ZMod p) = (b : ZMod p) := by linear_combination hsub
      have hab_mod : a % p = b % p := by
        have := congrArg ZMod.val hab_zmod
        simpa [ZMod.val_natCast] using this
      by_cases hap : a = p
      · rw [hap, Nat.mod_self] at hab_mod
        have hbp : p ∣ b := Nat.dvd_of_mod_eq_zero hab_mod.symm
        have : p ≤ b := Nat.le_of_dvd (by omega) hbp
        exact hab (by omega)
      · by_cases hbp : b = p
        · rw [hbp, Nat.mod_self] at hab_mod
          have hap' : p ∣ a := Nat.dvd_of_mod_eq_zero hab_mod
          have : p ≤ a := Nat.le_of_dvd (by omega) hap'
          exact hab (by omega)
        · rw [Nat.mod_eq_of_lt (lt_of_le_of_ne ha.2 hap),
              Nat.mod_eq_of_lt (lt_of_le_of_ne hb.2 hbp)] at hab_mod
          exact hab hab_mod

end Thsis.Unit136
