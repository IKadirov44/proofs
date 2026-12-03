import Statements.PutnamBench.Putnam1994B4

open Filter Topology
open PutnamBench

namespace Thsis.Unit179

private def seqX : ℕ → ℤ
  | 0 => 1
  | n + 1 => 3 * seqX n + 8 * seqY n
where
  seqY : ℕ → ℤ
  | 0 => 0
  | n + 1 => seqX n + 3 * seqY n

private def seqY : ℕ → ℤ
  | 0 => 0
  | n + 1 => seqX n + 3 * seqY n

-- Define mutually or via a pair to avoid mutual recursion issues
private def seqPair : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 =>
    let p := seqPair n
    (3 * p.1 + 8 * p.2, p.1 + 3 * p.2)

/-- Unit 179: PutnamBench.putnam_1994_b4 (Putnam 1994 B4). Prove exactly this statement; do not change it. -/
theorem proof (matgcd : Matrix (Fin 2) (Fin 2) ℤ → ℤ)
(A : Matrix (Fin 2) (Fin 2) ℤ)
(d : ℕ → ℤ)
(hmatgcd : ∀ M, matgcd M = Int.gcd (Int.gcd (Int.gcd (M 0 0) (M 0 1)) (M 1 0)) (M 1 1))
(hA : A 0 0 = 3 ∧ A 0 1 = 2 ∧ A 1 0 = 4 ∧ A 1 1 = 3)
(hd : ∀ n ≥ 1, d n = matgcd (A ^ n - 1))
: Tendsto d atTop atTop := by
  have hA_eq : A = !![3, 2; 4, 3] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hA.1, hA.2.1, hA.2.2.1, hA.2.2.2]
  have h_pow : ∀ n : ℕ, A ^ n = !![(seqPair n).1, 2 * (seqPair n).2; 4 * (seqPair n).2, (seqPair n).1] := by
    intro n
    induction n with
    | zero =>
      ext i j
      fin_cases i <;> fin_cases j <;> simp [seqPair]
    | succ n ih =>
      rw [pow_succ, ih, hA_eq]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [seqPair, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have h_pell : ∀ n : ℕ, (seqPair n).1 ^ 2 - 8 * (seqPair n).2 ^ 2 = 1 := by
    intro n
    induction n with
    | zero => simp [seqPair]
    | succ n ih =>
      dsimp [seqPair]
      nlinarith
  have h_pos : ∀ n : ℕ, 2 * (n : ℤ) + 1 ≤ (seqPair n).1 ∧ 0 ≤ (seqPair n).2 := by
    intro n
    induction n with
    | zero => simp [seqPair]
    | succ n ih =>
      dsimp [seqPair]
      omega
  have h_bound : ∀ n : ℕ, 1 ≤ n → (n : ℤ) ≤ d n ^ 2 := by
    intro n hn
    rw [hd n hn, hmatgcd, h_pow n]
    set x := (seqPair n).1
    set y := (seqPair n).2
    have hx_ge : 2 * (n : ℤ) + 1 ≤ x := (h_pos n).1
    have hy_nn : 0 ≤ y := (h_pos n).2
    have h_mat : (!![x, 2 * y; 4 * y, x] - (1 : Matrix (Fin 2) (Fin 2) ℤ)) 0 0 = x - 1 ∧
        (!![x, 2 * y; 4 * y, x] - (1 : Matrix (Fin 2) (Fin 2) ℤ)) 0 1 = 2 * y ∧
        (!![x, 2 * y; 4 * y, x] - (1 : Matrix (Fin 2) (Fin 2) ℤ)) 1 0 = 4 * y ∧
        (!![x, 2 * y; 4 * y, x] - (1 : Matrix (Fin 2) (Fin 2) ℤ)) 1 1 = x - 1 := by
      simp
    rw [h_mat.1, h_mat.2.1, h_mat.2.2.1, h_mat.2.2.2]
    let a : ℕ := (x - 1).toNat
    let b : ℕ := (2 * y).toNat
    have ha_cast : (a : ℤ) = x - 1 := Int.toNat_of_nonneg (by omega)
    have hb_cast : (b : ℤ) = 2 * y := Int.toNat_of_nonneg (by omega)
    have ha_ge : 2 * n ≤ a := by omega
    let g : ℕ := Nat.gcd a b
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left b (by omega)
    have hg_dvd_d : g ∣ Int.gcd (Int.gcd (Int.gcd (x - 1) (2 * y)) (4 * y)) (x - 1) := by
      apply Nat.dvd_gcd
      · apply Nat.dvd_gcd
        · have h_eq : Int.gcd (x - 1) (2 * y) = g := by
            rw [← ha_cast, ← hb_cast, Int.gcd_natCast_natCast]
          rw [h_eq]; simp
        · have h1 : g ∣ b := Nat.gcd_dvd_right a b
          have h2 : (b : ℤ) ∣ 4 * y := by rw [hb_cast]; exact ⟨2, by ring⟩
          have h3 : (g : ℤ) ∣ 4 * y := dvd_trans (Int.ofNat_dvd.mpr h1) h2
          exact Int.ofNat_dvd_left.mp h3
      · exact Int.ofNat_dvd_left.mp (dvd_trans (Int.ofNat_dvd.mpr (Nat.gcd_dvd_left a b)) (by rw [ha_cast]))
    have hd_pos : 0 < Int.gcd (Int.gcd (Int.gcd (x - 1) (2 * y)) (4 * y)) (x - 1) := by
      apply Nat.gcd_pos_of_pos_right
      omega
    have hg_le_d : (g : ℤ) ≤ (Int.gcd (Int.gcd (Int.gcd (x - 1) (2 * y)) (4 * y)) (x - 1) : ℤ) := by
      exact_mod_cast Nat.le_of_dvd hd_pos hg_dvd_d
    let u : ℕ := a / g
    let v : ℕ := b / g
    have hu_eq : g * u = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
    have hv_eq : g * v = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
    have huv_cop : Nat.Coprime u v := Nat.coprime_div_gcd_div_gcd hg_pos
    have h_pell_nat : a * (a + 2) = 2 * b ^ 2 := by
      have hp := h_pell n
      have h_int : (a : ℤ) * ((a : ℤ) + 2) = 2 * (b : ℤ) ^ 2 := by
        rw [ha_cast, hb_cast]; linarith
      exact_mod_cast h_int
    have h_div_g : u * (a + 2) = 2 * g * v ^ 2 := by
      have h1 : g * (u * (a + 2)) = g * (2 * g * v ^ 2) := by
        calc g * (u * (a + 2)) = (g * u) * (a + 2) := by ring
          _ = a * (a + 2) := by rw [hu_eq]
          _ = 2 * b ^ 2 := h_pell_nat
          _ = 2 * (g * v) ^ 2 := by rw [hv_eq]
          _ = g * (2 * g * v ^ 2) := by ring
      exact Nat.eq_of_mul_eq_mul_left hg_pos h1
    have hu_dvd : u ∣ 2 * g := by
      have h1 : u ∣ 2 * g * v ^ 2 := ⟨a + 2, h_div_g.symm⟩
      exact (huv_cop.pow_right 2).dvd_of_dvd_mul_right h1
    have hu_le : u ≤ 2 * g := Nat.le_of_dvd (by omega) hu_dvd
    have ha_le : a ≤ 2 * g ^ 2 := by
      calc a = g * u := hu_eq.symm
        _ ≤ g * (2 * g) := Nat.mul_le_mul_left g hu_le
        _ = 2 * g ^ 2 := by ring
    have hn_le_g : (n : ℤ) ≤ (g : ℤ) ^ 2 := by
      have : n ≤ g ^ 2 := by omega
      exact_mod_cast this
    nlinarith
  rw [tendsto_atTop_atTop]
  intro M
  refine ⟨M.toNat ^ 2 + 1, fun n hn => ?_⟩
  have h1 : (n : ℤ) ≤ d n ^ 2 := h_bound n (by omega)
  have h2 : M ≤ (M.toNat : ℤ) := Int.self_le_toNat M
  have h3 : (M.toNat : ℤ) ^ 2 < d n ^ 2 := by
    have : (M.toNat : ℤ) ^ 2 < n := by exact_mod_cast (by omega : M.toNat ^ 2 < n)
    linarith
  have hd_nn : 0 ≤ d n := by
    rw [hd n (by omega), hmatgcd]
    exact Int.natCast_nonneg _
  nlinarith

end Thsis.Unit179
