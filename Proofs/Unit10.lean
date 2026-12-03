import Statements.PutnamBench.Putnam1963A2

open Topology Filter
open PutnamBench

namespace Thsis.Unit10

/-- Unit 10: PutnamBench.putnam_1963_a2 (Putnam 1963 A2). Prove exactly this statement; do not change it. -/
theorem proof (f : ℕ → ℕ)
(hfpos : ∀ n, f n > 0)
(hfinc : StrictMonoOn f (Set.Ici 1))
(hf2 : f 2 = 2)
(hfmn : ∀ m n, m > 0 → n > 0 → IsRelPrime m n → f (m * n) = f m * f n)
: ∀ n > 0, f n = n := by
  have hf1 : f 1 = 1 := by
    have h12 : f (1 * 2) = f 1 * f 2 :=
      hfmn 1 2 (by omega) (by omega) (Nat.coprime_iff_isRelPrime.mp (by decide))
    rw [one_mul, hf2] at h12
    omega
  have hf3 : f 3 = 3 := by
    have h3_gt : f 3 > 2 := by
      rw [← hf2]
      exact hfinc (Set.mem_Ici.mpr (by omega)) (Set.mem_Ici.mpr (by omega)) (by omega)
    have h15 : f 15 = f 3 * f 5 :=
      hfmn 3 5 (by omega) (by omega) (Nat.coprime_iff_isRelPrime.mp (by decide))
    have h18 : f 18 = 2 * f 9 := by
      have := hfmn 2 9 (by omega) (by omega) (Nat.coprime_iff_isRelPrime.mp (by decide))
      rwa [hf2] at this
    have h10 : f 10 = 2 * f 5 := by
      have := hfmn 2 5 (by omega) (by omega) (Nat.coprime_iff_isRelPrime.mp (by decide))
      rwa [hf2] at this
    have h15_lt_18 : f 15 < f 18 :=
      hfinc (Set.mem_Ici.mpr (by omega)) (Set.mem_Ici.mpr (by omega)) (by omega)
    have h9_lt_10 : f 9 < f 10 :=
      hfinc (Set.mem_Ici.mpr (by omega)) (Set.mem_Ici.mpr (by omega)) (by omega)
    have hf5_pos : f 5 > 0 := hfpos 5
    have h_mul : f 3 * f 5 < 4 * f 5 := by omega
    have h3_lt_4 : f 3 < 4 := (Nat.mul_lt_mul_right hf5_pos).mp h_mul
    omega
  have hf6 : f 6 = 6 := by
    have := hfmn 2 3 (by omega) (by omega) (Nat.coprime_iff_isRelPrime.mp (by decide))
    rw [hf2, hf3] at this
    exact this
  have hf4 : f 4 = 4 := by
    have h34 : f 3 < f 4 := hfinc (Set.mem_Ici.mpr (by omega)) (Set.mem_Ici.mpr (by omega)) (by omega)
    have h45 : f 4 < f 5 := hfinc (Set.mem_Ici.mpr (by omega)) (Set.mem_Ici.mpr (by omega)) (by omega)
    have h56 : f 5 < f 6 := hfinc (Set.mem_Ici.mpr (by omega)) (Set.mem_Ici.mpr (by omega)) (by omega)
    omega
  have hf5 : f 5 = 5 := by
    have h45 : f 4 < f 5 := hfinc (Set.mem_Ici.mpr (by omega)) (Set.mem_Ici.mpr (by omega)) (by omega)
    have h56 : f 5 < f 6 := hfinc (Set.mem_Ici.mpr (by omega)) (Set.mem_Ici.mpr (by omega)) (by omega)
    omega
  intro n hn
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases (by omega : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n ≥ 6) with
      rfl | rfl | rfl | rfl | rfl | hn6
    · exact hf1
    · exact hf2
    · exact hf3
    · exact hf4
    · exact hf5
    · have hf_mul2_odd : ∀ r, r ≥ 1 → r % 2 = 1 → f (2 * r) = 2 * f r := by
        intro r hr hr_odd
        have hcop : IsRelPrime 2 r :=
          Nat.coprime_iff_isRelPrime.mp (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hr_odd))
        have h := hfmn 2 r (by omega) (by omega) hcop
        rwa [hf2] at h
      have h_prev : f (n - 1) = n - 1 := ih (n - 1) (by omega) (by omega)
      have h_lt_prev : f (n - 1) < f n :=
        hfinc (Set.mem_Ici.mpr (by omega)) (Set.mem_Ici.mpr (by omega)) (by omega)
      rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
      · have hk_eq : n = 2 * k := by omega
        rcases Nat.mod_two_eq_zero_or_one k with hk_even | hk_odd
        · have hk1_lt : k + 1 < n := by omega
          have hfk1 : f (k + 1) = k + 1 := ih (k + 1) hk1_lt (by omega)
          have hf_n2 : f (n + 2) = n + 2 := by
            have h := hf_mul2_odd (k + 1) (by omega) (by omega)
            rw [hfk1] at h
            have h2k2 : 2 * (k + 1) = n + 2 := by omega
            rwa [h2k2] at h
          have h1 : f n < f (n + 1) :=
            hfinc (Set.mem_Ici.mpr (by omega)) (Set.mem_Ici.mpr (by omega)) (by omega)
          have h2 : f (n + 1) < f (n + 2) :=
            hfinc (Set.mem_Ici.mpr (by omega)) (Set.mem_Ici.mpr (by omega)) (by omega)
          omega
        · have h := hf_mul2_odd k (by omega) hk_odd
          have hfk : f k = k := ih k (by omega) (by omega)
          rw [hfk] at h
          rwa [← hk_eq] at h
      · have hk_eq : n = 2 * k + 1 := by omega
        rcases Nat.mod_two_eq_zero_or_one k with hk_even | hk_odd
        · have hk1_lt : k + 1 < n := by omega
          have hfk1 : f (k + 1) = k + 1 := ih (k + 1) hk1_lt (by omega)
          have hf_n1 : f (n + 1) = n + 1 := by
            have h := hf_mul2_odd (k + 1) (by omega) (by omega)
            rw [hfk1] at h
            have h2k2 : 2 * (k + 1) = n + 1 := by omega
            rwa [h2k2] at h
          have h1 : f n < f (n + 1) :=
            hfinc (Set.mem_Ici.mpr (by omega)) (Set.mem_Ici.mpr (by omega)) (by omega)
          omega
        · have hk2_lt : k + 2 < n := by omega
          have hfk2 : f (k + 2) = k + 2 := ih (k + 2) hk2_lt (by omega)
          have hf_n3 : f (n + 3) = n + 3 := by
            have h := hf_mul2_odd (k + 2) (by omega) (by omega)
            rw [hfk2] at h
            have h2k4 : 2 * (k + 2) = n + 3 := by omega
            rwa [h2k4] at h
          have h1 : f n < f (n + 1) :=
            hfinc (Set.mem_Ici.mpr (by omega)) (Set.mem_Ici.mpr (by omega)) (by omega)
          have h2 : f (n + 1) < f (n + 2) :=
            hfinc (Set.mem_Ici.mpr (by omega)) (Set.mem_Ici.mpr (by omega)) (by omega)
          have h3 : f (n + 2) < f (n + 3) :=
            hfinc (Set.mem_Ici.mpr (by omega)) (Set.mem_Ici.mpr (by omega)) (by omega)
          omega

end Thsis.Unit10

