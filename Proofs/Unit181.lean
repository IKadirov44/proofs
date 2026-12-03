import Statements.PutnamBench.Putnam1994B6

open Filter Topology
open PutnamBench

namespace Thsis.Unit181

private lemma two_pow_10_mod101 : (2 : ZMod 101) ^ 10 = 14 := by
  have h1 : (2 : ZMod 101) ^ 10 = (1024 : ZMod 101) := by norm_num
  rw [h1]
  decide

private lemma two_pow_20_mod101 : (2 : ZMod 101) ^ 20 = -6 := by
  rw [show (20 : ℕ) = 10 * 2 by rfl, pow_mul, two_pow_10_mod101]
  decide

private lemma two_pow_50_mod101 : (2 : ZMod 101) ^ 50 = -1 := by
  rw [show (50 : ℕ) = 20 * 2 + 10 by rfl, pow_add, pow_mul, two_pow_20_mod101, two_pow_10_mod101]
  decide

private lemma two_pow_100_mod101 : (2 : ZMod 101) ^ 100 = 1 := by
  rw [show (100 : ℕ) = 50 * 2 by rfl, pow_mul, two_pow_50_mod101]
  norm_num

private lemma two_orderOf_101 : orderOf (2 : ZMod 101) = 100 := by
  have h100 : (2 : ZMod 101) ^ 100 = 1 := two_pow_100_mod101
  have h50 : (2 : ZMod 101) ^ 50 ≠ 1 := by
    rw [two_pow_50_mod101]
    decide
  have h20 : (2 : ZMod 101) ^ 20 ≠ 1 := by
    rw [two_pow_20_mod101]
    decide
  have hdvd : orderOf (2 : ZMod 101) ∣ 100 := orderOf_dvd_of_pow_eq_one h100
  have hle : orderOf (2 : ZMod 101) ≤ 100 := Nat.le_of_dvd (by norm_num) hdvd
  by_contra hne
  have hlt : orderOf (2 : ZMod 101) < 100 := lt_of_le_of_ne hle hne
  have hpos : 0 < orderOf (2 : ZMod 101) := Nat.pos_of_dvd_of_pos hdvd (by norm_num)
  have hquot_gt : 1 < 100 / orderOf (2 : ZMod 101) := by
    rw [Nat.lt_div_iff_mul_lt' hdvd]
    omega
  let q := (100 / orderOf (2 : ZMod 101)).minFac
  have hq_prime : q.Prime := Nat.minFac_prime (by omega)
  have hq_dvd_quot : q ∣ 100 / orderOf (2 : ZMod 101) := Nat.minFac_dvd _
  have hq_dvd_100 : q ∣ 100 := dvd_trans hq_dvd_quot (Nat.div_dvd_of_dvd hdvd)
  have hq_2_or_5 : q = 2 ∨ q = 5 := by
    have h100_eq : 100 = 2 ^ 2 * 5 ^ 2 := by norm_num
    rw [h100_eq] at hq_dvd_100
    rcases hq_prime.dvd_mul.mp hq_dvd_100 with h | h
    · left; exact ((Nat.dvd_prime Nat.prime_two).mp (hq_prime.dvd_of_dvd_pow h)).resolve_left hq_prime.ne_one
    · right; exact ((Nat.dvd_prime (by norm_num : Nat.Prime 5)).mp (hq_prime.dvd_of_dvd_pow h)).resolve_left hq_prime.ne_one
  rcases hq_2_or_5 with hq2 | hq5
  · have h_ord_50 : orderOf (2 : ZMod 101) ∣ 50 := by
      rcases hq_dvd_quot with ⟨t, ht⟩
      refine ⟨t, ?_⟩
      have hmul := Nat.mul_div_cancel' hdvd
      rw [ht, hq2] at hmul
      have hmul' : 2 * (orderOf (2 : ZMod 101) * t) = 2 * 50 := by
        calc 2 * (orderOf (2 : ZMod 101) * t) = orderOf (2 : ZMod 101) * (2 * t) := by ring
          _ = 100 := hmul
          _ = 2 * 50 := by norm_num
      exact (Nat.eq_of_mul_eq_mul_left (by norm_num) hmul').symm
    exact h50 (orderOf_dvd_iff_pow_eq_one.mp h_ord_50)
  · have h_ord_20 : orderOf (2 : ZMod 101) ∣ 20 := by
      rcases hq_dvd_quot with ⟨t, ht⟩
      refine ⟨t, ?_⟩
      have hmul := Nat.mul_div_cancel' hdvd
      rw [ht, hq5] at hmul
      have hmul' : 5 * (orderOf (2 : ZMod 101) * t) = 5 * 20 := by
        calc 5 * (orderOf (2 : ZMod 101) * t) = orderOf (2 : ZMod 101) * (5 * t) := by ring
          _ = 100 := hmul
          _ = 5 * 20 := by norm_num
      exact (Nat.eq_of_mul_eq_mul_left (by norm_num) hmul').symm
    exact h20 (orderOf_dvd_iff_pow_eq_one.mp h_ord_20)

private lemma two_pow_inj_mod101 {i j : ℕ} (hi : i < 100) (hj : j < 100)
    (h : (2 : ZMod 101) ^ i = (2 : ZMod 101) ^ j) : i = j := by
  have h2_ne : (2 : ZMod 101) ≠ 0 := by decide
  have : Fact (Nat.Prime 101) := ⟨by norm_num⟩
  wlog hij : i ≤ j generalizing i j
  · exact (this hj hi h.symm (by omega)).symm
  have hi_ne : (2 : ZMod 101) ^ i ≠ 0 := pow_ne_zero i h2_ne
  have h_sub : (2 : ZMod 101) ^ i * (2 : ZMod 101) ^ (j - i) = (2 : ZMod 101) ^ i * 1 := by
    rw [← pow_add, Nat.add_sub_of_le hij, mul_one, h]
  have h_one : (2 : ZMod 101) ^ (j - i) = 1 := mul_left_cancel₀ hi_ne h_sub
  have hdvd : orderOf (2 : ZMod 101) ∣ j - i := orderOf_dvd_of_pow_eq_one h_one
  rw [two_orderOf_101] at hdvd
  have : j - i = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
  omega

private lemma two_pow_mod_100 {i j : ℕ} (h : i ≡ j [MOD 100]) :
    (2 : ZMod 101) ^ i = (2 : ZMod 101) ^ j := by
  have h100 : (2 : ZMod 101) ^ 100 = 1 := two_pow_100_mod101
  have h_mod : i % 100 = j % 100 := h
  have hi : (2 : ZMod 101) ^ i = (2 : ZMod 101) ^ (i % 100) := by
    conv_lhs => rw [← Nat.div_add_mod i 100, pow_add, pow_mul, h100, one_pow, one_mul]
  have hj : (2 : ZMod 101) ^ j = (2 : ZMod 101) ^ (j % 100) := by
    conv_lhs => rw [← Nat.div_add_mod j 100, pow_add, pow_mul, h100, one_pow, one_mul]
  rw [hi, hj, h_mod]

/-- Unit 181: PutnamBench.putnam_1994_b6 (Putnam 1994 B6). Prove exactly this statement; do not change it. -/
theorem proof (n : ℕ → ℤ)
(hn : ∀ a : ℕ, n a = 101 * a - 100 * 2 ^ a)
: ∀ a b c d : Set.Icc 0 99, (n a + n b ≡ n c + n d [ZMOD 10100]) → (({a, b} : Set (Set.Icc 0 99)) = {c, d}) := by
  intro a b c d hcong
  have h100_dvd : (100 : ℤ) ∣ 10100 := ⟨101, by norm_num⟩
  have h101_dvd : (101 : ℤ) ∣ 10100 := ⟨100, by norm_num⟩
  have h_mod100 : (n a + n b ≡ n c + n d [ZMOD 100]) := hcong.of_dvd h100_dvd
  have h_mod101 : (n a + n b ≡ n c + n d [ZMOD 101]) := hcong.of_dvd h101_dvd
  have hn_100 : ∀ x : ℕ, (n x : ℤ) ≡ (x : ℤ) [ZMOD 100] := by
    intro x
    rw [hn x, Int.modEq_iff_dvd]
    refine ⟨-(x : ℤ) + (2 : ℤ) ^ x, by ring⟩
  have h_sum_100 : (a.1 + b.1) ≡ (c.1 + d.1) [MOD 100] := by
    have h1 := ((hn_100 a.1).add (hn_100 b.1)).symm.trans (h_mod100.trans ((hn_100 c.1).add (hn_100 d.1)))
    exact Int.natCast_modEq_iff.mp (by simpa using h1)
  have h_prod_101 : (2 : ZMod 101) ^ a.1 * (2 : ZMod 101) ^ b.1 =
      (2 : ZMod 101) ^ c.1 * (2 : ZMod 101) ^ d.1 := by
    rw [← pow_add, ← pow_add]
    exact two_pow_mod_100 h_sum_100
  have hn_101 : ∀ x : ℕ, (n x : ZMod 101) = (2 : ZMod 101) ^ x := by
    intro x
    rw [hn x]
    push_cast
    have h101 : (101 : ZMod 101) = 0 := by decide
    have h100 : (100 : ZMod 101) = -1 := by decide
    rw [h101, h100]
    ring
  have h_sum_101 : (2 : ZMod 101) ^ a.1 + (2 : ZMod 101) ^ b.1 =
      (2 : ZMod 101) ^ c.1 + (2 : ZMod 101) ^ d.1 := by
    have h1 : ((n a.1 + n b.1 : ℤ) : ZMod 101) = ((n c.1 + n d.1 : ℤ) : ZMod 101) :=
      (ZMod.intCast_eq_intCast_iff _ _ 101).mpr h_mod101
    push_cast at h1
    rwa [hn_101 a.1, hn_101 b.1, hn_101 c.1, hn_101 d.1] at h1
  have : Fact (Nat.Prime 101) := ⟨by norm_num⟩
  have h_quad : ((2 : ZMod 101) ^ c.1 - (2 : ZMod 101) ^ a.1) *
      ((2 : ZMod 101) ^ c.1 - (2 : ZMod 101) ^ b.1) = 0 := by
    calc ((2 : ZMod 101) ^ c.1 - (2 : ZMod 101) ^ a.1) *
          ((2 : ZMod 101) ^ c.1 - (2 : ZMod 101) ^ b.1)
        = (2 : ZMod 101) ^ c.1 * (2 : ZMod 101) ^ c.1 -
          (2 : ZMod 101) ^ c.1 * ((2 : ZMod 101) ^ a.1 + (2 : ZMod 101) ^ b.1) +
          (2 : ZMod 101) ^ a.1 * (2 : ZMod 101) ^ b.1 := by ring
      _ = (2 : ZMod 101) ^ c.1 * (2 : ZMod 101) ^ c.1 -
          (2 : ZMod 101) ^ c.1 * ((2 : ZMod 101) ^ c.1 + (2 : ZMod 101) ^ d.1) +
          (2 : ZMod 101) ^ c.1 * (2 : ZMod 101) ^ d.1 := by rw [h_sum_101, h_prod_101]
      _ = 0 := by ring
  have ha_lt : a.1 < 100 := Nat.lt_succ_of_le a.2.2
  have hb_lt : b.1 < 100 := Nat.lt_succ_of_le b.2.2
  have hc_lt : c.1 < 100 := Nat.lt_succ_of_le c.2.2
  have hd_lt : d.1 < 100 := Nat.lt_succ_of_le d.2.2
  rcases mul_eq_zero.mp h_quad with hca | hcb
  · have hac_pow : (2 : ZMod 101) ^ a.1 = (2 : ZMod 101) ^ c.1 := (sub_eq_zero.mp hca).symm
    have hac : a = c := Subtype.ext (two_pow_inj_mod101 ha_lt hc_lt hac_pow)
    have hbd_pow : (2 : ZMod 101) ^ b.1 = (2 : ZMod 101) ^ d.1 := by
      rw [hac_pow] at h_sum_101
      exact add_left_cancel h_sum_101
    have hbd : b = d := Subtype.ext (two_pow_inj_mod101 hb_lt hd_lt hbd_pow)
    rw [hac, hbd]
  · have hbc_pow : (2 : ZMod 101) ^ b.1 = (2 : ZMod 101) ^ c.1 := (sub_eq_zero.mp hcb).symm
    have hbc : b = c := Subtype.ext (two_pow_inj_mod101 hb_lt hc_lt hbc_pow)
    have had_pow : (2 : ZMod 101) ^ a.1 = (2 : ZMod 101) ^ d.1 := by
      rw [hbc_pow] at h_sum_101
      linear_combination h_sum_101
    have had : a = d := Subtype.ext (two_pow_inj_mod101 ha_lt hd_lt had_pow)
    rw [had, hbc, Set.pair_comm]

end Thsis.Unit181
