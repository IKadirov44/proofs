import Statements.PutnamBench.Putnam1972A5

open EuclideanGeometry Filter Topology Set
open PutnamBench

namespace Thsis.Unit88

/-- Unit 88: PutnamBench.putnam_1972_a5 (Putnam 1972 A5). Prove exactly this statement; do not change it. -/
theorem proof (n : ℕ)
(hn : n > 1)
: ¬((n : ℤ) ∣ 2^n - 1) := by
  intro hdiv
  have hn0 : n ≠ 0 := by omega
  have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by norm_num)
  have hdiv_nat : n ∣ 2 ^ n - 1 := by
    rw [← Int.natCast_dvd_natCast]
    simpa [Nat.cast_sub h1] using hdiv
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have : Fact p.Prime := ⟨hp⟩
  have hp_dvd : p ∣ 2 ^ n - 1 := (Nat.minFac_dvd n).trans hdiv_nat
  have hp_ne_two : p ≠ 2 := by
    intro h2
    have h2_dvd : 2 ∣ 2 ^ n - 1 := h2 ▸ hp_dvd
    have heven : 2 ∣ 2 ^ n := dvd_pow_self 2 hn0
    omega
  have hcop : Nat.Coprime 2 p := (hp.coprime_iff_not_dvd.mpr fun h =>
    hp_ne_two ((Nat.dvd_prime Nat.prime_two).mp h |>.resolve_left hp.ne_one)).symm
  let u : (ZMod p)ˣ := ZMod.unitOfCoprime 2 hcop
  have hu_n : u ^ n = 1 := by
    ext
    simp only [u, Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Units.val_one]
    have hz : ((2 ^ n - 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff (2 ^ n - 1) p).mpr hp_dvd
    rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, sub_eq_zero] at hz
    exact hz
  have hu_p : u ^ (p - 1) = 1 := ZMod.units_pow_card_sub_one_eq_one p u
  have hord_n : orderOf u ∣ n := orderOf_dvd_of_pow_eq_one hu_n
  have hord_p : orderOf u ∣ p - 1 := orderOf_dvd_of_pow_eq_one hu_p
  have hord_pos : 0 < orderOf u := orderOf_pos u
  have hord_one : orderOf u = 1 := by
    by_contra hne
    let q := (orderOf u).minFac
    have hq : q.Prime := Nat.minFac_prime hne
    have hq_dvd : q ∣ orderOf u := Nat.minFac_dvd (orderOf u)
    have hp_le_q : p ≤ q := Nat.minFac_le_of_dvd hq.two_le (hq_dvd.trans hord_n)
    have hq_le_p1 : q ≤ p - 1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) (hq_dvd.trans hord_p)
    have hp_pos : 0 < p := hp.pos
    omega
  have hu1 : u = 1 := orderOf_eq_one_iff.mp hord_one
  have h21 : (2 : ZMod p) = 1 := by
    simpa [u] using congrArg Units.val hu1
  have h10 : (1 : ZMod p) = 0 := by linear_combination h21
  exact one_ne_zero h10

end Thsis.Unit88

