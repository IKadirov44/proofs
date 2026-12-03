import Statements.PutnamBench.Putnam1973B3

open Nat Set MeasureTheory Topology Filter
open PutnamBench

namespace Thsis.Unit100

/-- Unit 100: PutnamBench.putnam_1973_b3 (Putnam 1973 B3). Prove exactly this statement; do not change it. -/
theorem proof (p : ℕ)
(pgt1 : p > 1)
(hprime : ∀ x ∈ Set.Ico 0 p, Nat.Prime (x^2 - x + p))
: ∃! triple : ℤ × ℤ × ℤ, let (a,b,c) := triple; b^2 - 4*a*c = 1 - 4*p ∧ 0 < a ∧ a ≤ c ∧ -a ≤ b ∧ b < a := by
  refine ⟨(1, -1, (p : ℤ)), ⟨by ring, by omega, by omega, by omega, by omega⟩, ?_⟩
  rintro ⟨a, b, c⟩ ⟨hdisc, ha0, hac, hba1, hba2⟩
  have hb_odd : b % 2 = 1 := by
    have : b ^ 2 % 2 = 1 := by
      set k := a * c
      rw [show b ^ 2 = 1 - 4 * (p : ℤ) + 4 * k by linarith]
      omega
    rcases Int.emod_two_eq_zero_or_one b with h0 | h1
    · exfalso
      have : b ^ 2 % 2 = 0 := by rw [sq, Int.mul_emod, h0]; norm_num
      omega
    · exact h1
  have ha1 : a = 1 := by
    by_contra ha_ne
    have ha2 : 2 ≤ a := by omega
    have h3a2 : 3 * a ^ 2 ≤ 4 * (p : ℤ) - 1 := by
      have h1 : b ^ 2 ≤ a ^ 2 := by nlinarith
      have h2 : a ^ 2 ≤ a * c := by nlinarith
      linarith
    have hap : a < (p : ℤ) := by nlinarith
    have h_exists_y : ∃ y : ℕ, y < p ∧ (a.toNat) ∣ (y ^ 2 - y + p) := by
      by_cases hb1 : b ≤ 1
      · let yz : ℤ := (1 - b) / 2
        have hyz_eq : 1 - b = 2 * yz := by omega
        have hyz0 : 0 ≤ yz := by omega
        have hyz_lt : yz < (p : ℤ) := by nlinarith
        refine ⟨yz.toNat, by omega, ?_⟩
        have hcast : (yz.toNat : ℤ) = yz := Int.toNat_of_nonneg hyz0
        have hy_le : yz.toNat ≤ yz.toNat ^ 2 := Nat.le_self_pow (by norm_num) _
        rw [← Int.natCast_dvd_natCast]
        have ha_cast : ((a.toNat : ℕ) : ℤ) = a := Int.toNat_of_nonneg (by omega)
        rw [ha_cast, Nat.cast_add, Nat.cast_sub hy_le, Nat.cast_pow, hcast]
        refine ⟨c, ?_⟩
        nlinarith
      · have hb3 : 3 ≤ b := by omega
        let yz : ℤ := (1 - b) / 2 + a
        have hyz_eq : 1 - b = 2 * (yz - a) := by omega
        have hyz0 : 0 ≤ yz := by omega
        have hyz_lt : yz < (p : ℤ) := by omega
        refine ⟨yz.toNat, by omega, ?_⟩
        have hcast : (yz.toNat : ℤ) = yz := Int.toNat_of_nonneg hyz0
        have hy_le : yz.toNat ≤ yz.toNat ^ 2 := Nat.le_self_pow (by norm_num) _
        rw [← Int.natCast_dvd_natCast]
        have ha_cast : ((a.toNat : ℕ) : ℤ) = a := Int.toNat_of_nonneg (by omega)
        rw [ha_cast, Nat.cast_add, Nat.cast_sub hy_le, Nat.cast_pow, hcast]
        refine ⟨c + 2 * yz - a - 1, ?_⟩
        nlinarith
    obtain ⟨y, hyp, hdvd⟩ := h_exists_y
    have hpy : Nat.Prime (y ^ 2 - y + p) := hprime y ⟨Nat.zero_le y, hyp⟩
    rcases hpy.eq_one_or_self_of_dvd a.toNat hdvd with h1 | h2
    · omega
    · have hy_le : y ≤ y ^ 2 := Nat.le_self_pow (by norm_num) _
      omega
  subst ha1
  have hb1 : b = -1 := by omega
  subst hb1
  have hc : c = (p : ℤ) := by linarith
  subst hc
  rfl

end Thsis.Unit100

