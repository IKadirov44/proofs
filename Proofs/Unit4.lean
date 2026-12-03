import Statements.PutnamBench.Putnam1962A6

open PutnamBench

namespace Thsis.Unit4

/-- Unit 4: PutnamBench.putnam_1962_a6 (Putnam 1962 A6). Prove exactly this statement; do not change it. -/
theorem proof (S : Set ℚ)
(hSadd : ∀ a ∈ S, ∀ b ∈ S, a + b ∈ S)
(hSprod : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S)
(hScond : ∀ r : ℚ, (r ∈ S ∨ -r ∈ S ∨ r = 0) ∧ ¬(r ∈ S ∧ -r ∈ S) ∧ ¬(r ∈ S ∧ r = 0) ∧ ¬(-r ∈ S ∧ r = 0))
: S = { r : ℚ | r > 0 } := by
  have h1 : (1 : ℚ) ∈ S := by
    rcases (hScond 1).1 with h | h | h
    · exact h
    · simpa using hSprod (-1) h (-1) h
    · norm_num at h
  have hnat : ∀ n : ℕ, 0 < n → (n : ℚ) ∈ S := by
    have hsucc : ∀ k : ℕ, ((k + 1 : ℕ) : ℚ) ∈ S := by
      intro k
      induction k with
      | zero => simpa using h1
      | succ k ih =>
        have : ((k + 1 + 1 : ℕ) : ℚ) = ((k + 1 : ℕ) : ℚ) + 1 := by push_cast; ring
        rw [this]
        exact hSadd _ ih _ h1
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    exact hsucc k
  have hpos : ∀ r : ℚ, 0 < r → r ∈ S := by
    intro r hr
    rcases (hScond r).1 with h | h | h
    · exact h
    · exfalso
      have hden : (r.den : ℚ) ∈ S := hnat r.den r.pos
      have hnum_pos : 0 < r.num := Rat.num_pos.mpr hr
      obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (le_of_lt hnum_pos)
      have hm_pos : 0 < m := by omega
      have hnum : (r.num : ℚ) ∈ S := by
        have hcast : (r.num : ℚ) = (m : ℚ) := by rw [hm]; norm_cast
        rw [hcast]
        exact hnat m hm_pos
      have hneg_num : -(r.num : ℚ) ∈ S := by
        have hmul := hSprod (r.den : ℚ) hden (-r) h
        have heq : (r.den : ℚ) * (-r) = -(r.num : ℚ) := by
          have := Rat.mul_den_eq_num r
          linarith
        rwa [heq] at hmul
      exact (hScond (r.num : ℚ)).2.1 ⟨hnum, hneg_num⟩
    · linarith
  ext r
  constructor
  · intro hr
    rcases lt_trichotomy r 0 with hlt | rfl | hgt
    · exfalso
      exact (hScond r).2.1 ⟨hr, hpos (-r) (neg_pos.mpr hlt)⟩
    · exfalso
      exact (hScond 0).2.2.1 ⟨hr, rfl⟩
    · exact hgt
  · exact hpos r

end Thsis.Unit4

