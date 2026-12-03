import Statements.PutnamBench.Putnam1965B3

open EuclideanGeometry Topology Filter Complex
open PutnamBench

namespace Thsis.Unit30

/-- Unit 30: PutnamBench.putnam_1965_b3 (Putnam 1965 B3). Prove exactly this statement; do not change it. -/
theorem proof : {(a, b, c) : ℤ × ℤ × ℤ | a > 0 ∧ a ≤ b ∧ c > 0 ∧ a^2 + b^2 = c^2 ∧ a*b/(2 : ℚ) = 2*(a + b + c)}.ncard = 3 := by
  have hset : {(a, b, c) : ℤ × ℤ × ℤ | a > 0 ∧ a ≤ b ∧ c > 0 ∧ a^2 + b^2 = c^2 ∧ a*b/(2 : ℚ) = 2*(a + b + c)} =
      {(9, 40, 41), (10, 24, 26), (12, 16, 20)} := by
    ext ⟨a, b, c⟩
    simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨ha, hab, hc, hpyth, harea⟩
      have harea_z : a * b = 4 * (a + b + c) := by
        have hq : ((a * b : ℤ) : ℚ) = ((4 * (a + b + c) : ℤ) : ℚ) := by
          push_cast
          linarith
        exact_mod_cast hq
      have hc4 : 4 * c = a * b - 4 * a - 4 * b := by linarith
      have h16 : 16 * (a ^ 2 + b ^ 2) = (a * b - 4 * a - 4 * b) ^ 2 := by
        calc 16 * (a ^ 2 + b ^ 2) = (4 * c) ^ 2 := by rw [hpyth]; ring
          _ = (a * b - 4 * a - 4 * b) ^ 2 := by rw [hc4]
      have hprod_z : a * b * ((a - 8) * (b - 8) - 32) = 0 := by linarith
      have hfac : (a - 8) * (b - 8) = 32 := by
        rcases mul_eq_zero.mp hprod_z with h0 | h0
        · exfalso; nlinarith
        · linarith
      have ha_gt8 : 8 < a := by
        by_contra hle
        push Not at hle
        have h1 : 0 < 8 - a ∨ a = 8 := by omega
        rcases h1 with h1 | rfl
        · have hb_lt8 : b < 8 := by nlinarith
          have ha_ge1 : 1 ≤ a := by omega
          have hb_ge1 : 1 ≤ b := by omega
          have h8a : 8 - a ≤ 7 := by omega
          have h8b : 8 - b ≤ 7 := by omega
          nlinarith
        · norm_num at hfac
      have ha_le13 : a ≤ 13 := by nlinarith
      interval_cases a
      · have hb40 : b = 40 := by omega
        have hc41 : c = 41 := by omega
        simp [hb40, hc41]
      · have hb24 : b = 24 := by omega
        have hc26 : c = 26 := by omega
        simp [hb24, hc26]
      · omega
      · have hb16 : b = 16 := by omega
        have hc20 : c = 20 := by omega
        simp [hb16, hc20]
      · omega
    · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;>
        refine ⟨by omega, by omega, by omega, by norm_num, by norm_num⟩
  rw [hset, Set.ncard_insert_of_notMem (by decide), Set.ncard_insert_of_notMem (by decide),
    Set.ncard_singleton]

end Thsis.Unit30

