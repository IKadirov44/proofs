import Statements.PutnamBench.Putnam1977A5

open RingHom Set Nat
open PutnamBench

namespace Thsis.Unit113

/-- Unit 113: PutnamBench.putnam_1977_a5 (Putnam 1977 A5). Prove exactly this statement; do not change it. -/
theorem proof (p m n : ℕ)
(hp : Nat.Prime p)
(hmgen : m ≥ n)
: (choose (p * m) (p * n) ≡ choose m n [MOD p]) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.natCast_eq_natCast_iff]
  have h_fro : (1 + Polynomial.X : Polynomial (ZMod p)) ^ (p * m) = (1 + Polynomial.X ^ p) ^ m := by
    rw [pow_mul, add_pow_char, one_pow]
  have h_coeff := congrArg (fun f : Polynomial (ZMod p) => f.coeff (p * n)) h_fro
  have h_lhs : ((1 + Polynomial.X : Polynomial (ZMod p)) ^ (p * m)).coeff (p * n) =
      (choose (p * m) (p * n) : ZMod p) := by
    rw [add_comm, add_pow]
    simp only [one_pow, mul_one, Polynomial.finsetSum_coeff, Polynomial.coeff_mul_natCast,
      Polynomial.coeff_X_pow, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_range]
    split_ifs with h
    · rfl
    · simp only [not_lt] at h
      rw [choose_eq_zero_of_lt (Nat.lt_of_succ_le h)]
      simp
  have h_rhs : ((1 + Polynomial.X ^ p : Polynomial (ZMod p)) ^ m).coeff (p * n) =
      (choose m n : ZMod p) := by
    rw [add_comm, add_pow]
    simp only [one_pow, mul_one, ← pow_mul, Polynomial.finsetSum_coeff,
      Polynomial.coeff_mul_natCast, Polynomial.coeff_X_pow]
    have h_eq : ∀ i : ℕ, (if p * n = p * i then (1 : ZMod p) else 0) * (choose m i : ZMod p) =
        if n = i then (choose m i : ZMod p) else 0 := by
      intro i
      split_ifs with h1 h2 h2
      · exact one_mul _
      · exact absurd (Nat.eq_of_mul_eq_mul_left hp.pos h1) h2
      · exact absurd (congrArg (p * ·) h2) h1
      · simp
    simp_rw [h_eq, Finset.sum_ite_eq]
    rw [if_pos (Finset.mem_range.mpr (Nat.lt_succ_of_le hmgen))]
  rw [h_lhs, h_rhs] at h_coeff
  exact h_coeff

end Thsis.Unit113

