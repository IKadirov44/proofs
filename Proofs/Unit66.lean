import Statements.PutnamBench.Putnam1969B1

open Matrix Filter Topology Set Nat
open PutnamBench

namespace Thsis.Unit66

private lemma mod24_pair : ∀ r s : Fin 24, (r.val * s.val + 1) % 24 = 0 → (r.val + s.val) % 24 = 0 := by
  decide

private lemma mod24_no_sq : ∀ r : Fin 24, (r.val * r.val + 1) % 24 ≠ 0 := by
  decide

/-- Unit 66: PutnamBench.putnam_1969_b1 (Putnam 1969 B1). Prove exactly this statement; do not change it. -/
theorem proof (n : ℕ)
(hnpos : n > 0)
(hn : 24 ∣ n + 1)
: 24 ∣ ∑ d ∈ divisors n, d := by
  have hn_mod : (n + 1) % 24 = 0 := Nat.mod_eq_zero_of_dvd hn
  let Slt := (divisors n).filter (fun d => d * d < n)
  let Sgt := (divisors n).filter (fun d => n < d * d)
  have hno_sq : ∀ d : ℕ, d * d ≠ n := by
    intro d hd
    have h1 : ((d % 24) * (d % 24) + 1) % 24 = 0 := by
      have h2 : ((d % 24) * (d % 24) + 1) % 24 = (d * d + 1) % 24 := by
        simp [Nat.add_mod, Nat.mul_mod]
      rw [h2, hd, hn_mod]
    exact mod24_no_sq ⟨d % 24, Nat.mod_lt d (by norm_num)⟩ h1
  have hunion : divisors n = Slt ∪ Sgt := by
    ext d
    simp only [Slt, Sgt, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hd
      rcases lt_trichotomy (d * d) n with h | h | h
      · exact Or.inl ⟨hd, h⟩
      · exact False.elim (hno_sq d h)
      · exact Or.inr ⟨hd, h⟩
    · rintro (⟨hd, _⟩ | ⟨hd, _⟩) <;> exact hd
  have hdisj : Disjoint Slt Sgt := by
    rw [Finset.disjoint_left]
    intro d hd1 hd2
    simp only [Slt, Sgt, Finset.mem_filter] at hd1 hd2
    omega
  have hsum_gt : ∑ e ∈ Sgt, e = ∑ d ∈ Slt, (n / d) := by
    refine (Finset.sum_bij (fun d _ => n / d) ?_ ?_ ?_ ?_).symm
    · intro d hd
      simp only [Slt, Sgt, Finset.mem_filter, Nat.mem_divisors] at hd ⊢
      rcases hd with ⟨⟨hd_dvd, hn0⟩, hlt⟩
      have hmul : d * (n / d) = n := Nat.mul_div_cancel' hd_dvd
      refine ⟨⟨Nat.div_dvd_of_dvd hd_dvd, hn0⟩, ?_⟩
      have hlt2 : d < n / d := by nlinarith
      nlinarith
    · intro d₁ hd₁ d₂ hd₂ heq
      simp only [Slt, Finset.mem_filter, Nat.mem_divisors] at hd₁ hd₂
      have h1 : d₁ * (n / d₁) = n := Nat.mul_div_cancel' hd₁.1.1
      have h2 : d₂ * (n / d₂) = n := Nat.mul_div_cancel' hd₂.1.1
      have hpos : 0 < n / d₁ := by
        by_contra h
        have h0 : n / d₁ = 0 := Nat.eq_zero_of_not_pos h
        rw [h0, mul_zero] at h1
        omega
      rw [heq] at h1
      nlinarith
    · intro e he
      simp only [Slt, Sgt, Finset.mem_filter, Nat.mem_divisors] at he ⊢
      rcases he with ⟨⟨he_dvd, hn0⟩, hgt⟩
      have hmul : e * (n / e) = n := Nat.mul_div_cancel' he_dvd
      refine ⟨n / e, ⟨⟨Nat.div_dvd_of_dvd he_dvd, hn0⟩, ?_⟩, ?_⟩
      · have hlt2 : n / e < e := by nlinarith
        nlinarith
      · have hd_pos : 0 < n / e := by
          by_contra h
          have h0 : n / e = 0 := Nat.eq_zero_of_not_pos h
          rw [h0, mul_zero] at hmul
          omega
        exact Nat.div_eq_of_eq_mul_left hd_pos hmul.symm
    · intro _ _
      rfl
  rw [hunion, Finset.sum_union hdisj, hsum_gt, ← Finset.sum_add_distrib]
  refine Finset.dvd_sum fun d hd => ?_
  simp only [Slt, Finset.mem_filter, Nat.mem_divisors] at hd
  have hmul : d * (n / d) = n := Nat.mul_div_cancel' hd.1.1
  have h1 : ((d % 24) * ((n / d) % 24) + 1) % 24 = 0 := by
    have h2 : ((d % 24) * ((n / d) % 24) + 1) % 24 = (d * (n / d) + 1) % 24 := by
      simp [Nat.add_mod, Nat.mul_mod]
    rw [h2, hmul, hn_mod]
  have h3 := mod24_pair ⟨d % 24, Nat.mod_lt d (by norm_num)⟩
    ⟨(n / d) % 24, Nat.mod_lt (n / d) (by norm_num)⟩ h1
  rw [Nat.dvd_iff_mod_eq_zero]
  have h4 : (d + n / d) % 24 = (d % 24 + (n / d) % 24) % 24 := Nat.add_mod d (n / d) 24
  rw [h4]
  exact h3

end Thsis.Unit66
