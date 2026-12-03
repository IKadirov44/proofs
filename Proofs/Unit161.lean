import Statements.PutnamBench.Putnam1991B4

open Filter Topology
open PutnamBench

namespace Thsis.Unit161

private lemma choose_add_self_modEq {p j : ℕ} (hp : p.Prime) (hj : j < p) :
    (p + j).choose j ≡ 1 [MOD p] := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.natCast_eq_natCast_iff]
  have h_desc : (p + j).descFactorial j = j.factorial * (p + j).choose j :=
    Nat.descFactorial_eq_factorial_mul_choose (p + j) j
  have h_prod1 : ((p + j).descFactorial j : ZMod p) =
      ∏ k ∈ Finset.range j, ((p + j - k : ℕ) : ZMod p) := by
    rw [Nat.descFactorial_eq_prod_range]
    push_cast
    rfl
  have h_prod2 : (j.descFactorial j : ZMod p) =
      ∏ k ∈ Finset.range j, ((j - k : ℕ) : ZMod p) := by
    rw [Nat.descFactorial_eq_prod_range]
    push_cast
    rfl
  have h_eq_prod : (∏ k ∈ Finset.range j, ((p + j - k : ℕ) : ZMod p)) =
      ∏ k ∈ Finset.range j, ((j - k : ℕ) : ZMod p) := by
    refine Finset.prod_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    have h1 : p + j - k = p + (j - k) := by omega
    rw [h1]
    simp
  have h_lhs : ((p + j).descFactorial j : ZMod p) = (j.factorial : ZMod p) := by
    rw [h_prod1, h_eq_prod, ← h_prod2, Nat.descFactorial_self]
  have h_mul : (j.factorial : ZMod p) * ((p + j).choose j : ZMod p) = (j.factorial : ZMod p) * 1 := by
    calc (j.factorial : ZMod p) * ((p + j).choose j : ZMod p)
        = ((j.factorial * (p + j).choose j : ℕ) : ZMod p) := by push_cast; rfl
      _ = ((p + j).descFactorial j : ZMod p) := by rw [← h_desc]
      _ = (j.factorial : ZMod p) := h_lhs
      _ = (j.factorial : ZMod p) * 1 := (mul_one _).symm
  have h_ne : (j.factorial : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff, hp.dvd_factorial]
    omega
  simpa using mul_left_cancel₀ h_ne h_mul

private lemma two_mul_choose_modEq {p : ℕ} (hp : p.Prime) :
    (2 * p).choose p ≡ 2 [MOD p ^ 2] := by
  rw [two_mul, Nat.add_choose_eq]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => p.choose a * p.choose b)]
  rw [Finset.sum_range_succ, Nat.sub_self, Nat.choose_self, Nat.choose_zero_right, one_mul]
  cases p with
  | zero => exact absurd hp Nat.not_prime_zero
  | succ p' =>
    rw [Finset.sum_range_succ', Nat.sub_zero, Nat.choose_zero_right, Nat.choose_self, one_mul]
    have h_mid : ∑ k ∈ Finset.range p', p'.succ.choose (k + 1) * p'.succ.choose (p'.succ - (k + 1)) ≡
        0 [MOD p'.succ ^ 2] := by
      rw [Nat.modEq_zero_iff_dvd]
      refine Finset.dvd_sum fun k hk => ?_
      rw [Finset.mem_range] at hk
      have h1 : p'.succ ∣ p'.succ.choose (k + 1) :=
        hp.dvd_choose_self (by omega) (by omega)
      have h2 : p'.succ ∣ p'.succ.choose (p'.succ - (k + 1)) :=
        hp.dvd_choose_self (by omega) (by omega)
      rw [sq]
      exact mul_dvd_mul h1 h2
    calc (∑ k ∈ Finset.range p', p'.succ.choose (k + 1) * p'.succ.choose (p'.succ - (k + 1)) + 1) + 1
        ≡ (0 + 1) + 1 [MOD p'.succ ^ 2] := (h_mid.add_right 1).add_right 1
      _ = 2 := rfl

/-- Unit 161: PutnamBench.putnam_1991_b4 (Putnam 1991 B4). Prove exactly this statement; do not change it. -/
theorem proof (p : ℕ)
(podd : Odd p)
(pprime : Prime p)
: (∑ j : Fin (p + 1), (p.choose j) * ((p + j).choose j)) ≡ (2 ^ p + 1) [MOD (p ^ 2)] := by
  have hp : p.Prime := Nat.prime_iff.mpr pprime
  rw [Fin.sum_univ_eq_sum_range (fun j => p.choose j * (p + j).choose j)]
  rw [Finset.sum_range_succ, Nat.choose_self, one_mul]
  have h_sum_lt : ∑ j ∈ Finset.range p, p.choose j * (p + j).choose j ≡
      ∑ j ∈ Finset.range p, p.choose j [MOD p ^ 2] := by
    refine Nat.ModEq.sum fun j hj => ?_
    rw [Finset.mem_range] at hj
    by_cases hj0 : j = 0
    · subst hj0; simp; rfl
    · have h1 : p ∣ p.choose j := hp.dvd_choose_self hj0 hj
      have h_mod : 1 ≡ (p + j).choose j [MOD p] := (choose_add_self_modEq hp hj).symm
      have h_pos : 1 ≤ (p + j).choose j := Nat.choose_pos (by omega)
      have h2 : p ∣ (p + j).choose j - 1 := (Nat.modEq_iff_dvd' h_pos).mp h_mod
      have h_dvd : p ^ 2 ∣ p.choose j * ((p + j).choose j - 1) := by
        rw [sq]
        exact mul_dvd_mul h1 h2
      have h_eq : p.choose j * (p + j).choose j =
          p.choose j * ((p + j).choose j - 1) + p.choose j := by
        calc p.choose j * (p + j).choose j
            = p.choose j * (((p + j).choose j - 1) + 1) := by rw [Nat.sub_add_cancel h_pos]
          _ = p.choose j * ((p + j).choose j - 1) + p.choose j := by ring
      rw [h_eq]
      exact (Nat.modEq_zero_iff_dvd.mpr h_dvd).add_right _ |>.trans (by rw [zero_add])
  have h_last : (p + p).choose p ≡ 2 [MOD p ^ 2] := by
    rw [← two_mul]
    exact two_mul_choose_modEq hp
  have h_comb := h_sum_lt.add h_last
  have h_binom : ∑ j ∈ Finset.range p, p.choose j + 1 = 2 ^ p := by
    have := Nat.sum_range_choose p
    rw [Finset.sum_range_succ, Nat.choose_self] at this
    exact this
  calc ∑ j ∈ Finset.range p, p.choose j * (p + j).choose j + (p + p).choose p
      ≡ ∑ j ∈ Finset.range p, p.choose j + 2 [MOD p ^ 2] := h_comb
    _ = (∑ j ∈ Finset.range p, p.choose j + 1) + 1 := by ring
    _ = 2 ^ p + 1 := by rw [h_binom]

end Thsis.Unit161
