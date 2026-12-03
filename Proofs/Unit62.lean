import Statements.PutnamBench.Putnam1969A2

open Matrix Filter Topology Set Nat
open PutnamBench

namespace Thsis.Unit62

private def Lmat (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if i = j then 1 else if i.1 = j.1 + 1 then -1 else 0

private noncomputable def Umat (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if i = j then 1 else if i.1 = 0 ∧ 1 ≤ j.1 then (1 / 2 : ℝ) else 0

private noncomputable def Cmat (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    if i.1 = 0 ∧ j.1 = 0 then ((n : ℝ) - 1) / 2
    else if i = j then -2
    else if j.1 = 0 then 1
    else 0

private lemma Lmat_det (n : ℕ) : (Lmat n).det = 1 := by
  have htri : (Lmat n).IsLowerTriangular := by
    intro i j hij
    have h1 : i ≠ j := ne_of_lt hij
    have h2 : i.1 ≠ j.1 + 1 := by have : i.1 < j.1 := hij; omega
    simp [Lmat, h1, h2]
  rw [Matrix.det_of_isLowerTriangular _ htri]
  simp [Lmat]

private lemma Umat_det (n : ℕ) : (Umat n).det = 1 := by
  have htri : (Umat n).IsUpperTriangular := by
    intro i j hij
    have h1 : i ≠ j := ne_of_gt hij
    have h2 : i.1 ≠ 0 := by have : j.1 < i.1 := hij; omega
    simp [Umat, h1, h2]
  rw [Matrix.det_of_isUpperTriangular htri]
  simp [Umat]

private lemma Cmat_det (m : ℕ) :
    (Cmat (m + 2)).det = (((m + 2 : ℕ) : ℝ) - 1) / 2 * (-2 : ℝ) ^ (m + 1) := by
  have htri : (Cmat (m + 2)).IsLowerTriangular := by
    intro i j hij
    have h1 : i ≠ j := ne_of_lt hij
    have h2 : j ≠ 0 := fun h => by subst h; exact Fin.not_lt_zero _ hij
    simp [Cmat, h1, h2]
  rw [Matrix.det_of_isLowerTriangular _ htri, Fin.prod_univ_succ]
  have h0 : Cmat (m + 2) 0 0 = (((m + 2 : ℕ) : ℝ) - 1) / 2 := by simp [Cmat]
  have hsucc : ∀ k : Fin (m + 1), Cmat (m + 2) k.succ k.succ = -2 := by
    intro k
    simp [Cmat]
  rw [h0]
  simp_rw [hsucc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private lemma Lmat_mul_D_eq (m : ℕ) (i j : Fin (m + 2)) :
    (Lmat (m + 2) * Matrix.of (fun a b : Fin (m + 2) => |(a : ℝ) - (b : ℝ)|)) i j =
      if i.1 = 0 then (j : ℝ) else if j.1 < i.1 then 1 else -1 := by
  rw [Matrix.mul_apply]
  refine Fin.cases ?_ (fun i' => ?_) i
  · rw [Finset.sum_eq_single 0]
    · simp [Lmat]
    · intro k _ hk0
      have hk : k.1 ≠ 0 := fun h => hk0 (Fin.ext h)
      simp [Lmat, hk0.symm]
    · intro h; exact absurd (Finset.mem_univ 0) h
  · have h_sum : (∑ k : Fin (m + 2), Lmat (m + 2) i'.succ k * |(k : ℝ) - (j : ℝ)|) =
        Lmat (m + 2) i'.succ i'.succ * |(i'.succ : ℝ) - (j : ℝ)| +
        Lmat (m + 2) i'.succ i'.castSucc * |(i'.castSucc : ℝ) - (j : ℝ)| := by
      have hne : i'.succ ≠ i'.castSucc := by
        intro h
        have := congrArg Fin.val h
        simp at this
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i'.succ),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩)]
      have h0 : ∑ k ∈ (Finset.univ.erase i'.succ).erase i'.castSucc,
          Lmat (m + 2) i'.succ k * |(k : ℝ) - (j : ℝ)| = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk
        have hk1 : i'.succ ≠ k := hk.2.symm
        have hk2 : i'.succ.1 ≠ k.1 + 1 := by
          intro h
          apply hk.1
          ext
          simp only [Fin.val_succ, Fin.val_castSucc] at h ⊢
          omega
        have hk2' : i'.1 ≠ k.1 := fun h => hk2 (by simp [h])
        simp [Lmat, hk1, hk2']
      rw [h0, add_zero]
    simp only [Matrix.of_apply]
    rw [h_sum]
    have hL1 : Lmat (m + 2) i'.succ i'.succ = 1 := by simp [Lmat]
    have hL2 : Lmat (m + 2) i'.succ i'.castSucc = -1 := by
      have hne : i'.succ ≠ i'.castSucc := by
        intro h; have := congrArg Fin.val h; simp at this
      simp [Lmat, hne]
    rw [hL1, hL2, one_mul, neg_one_mul]
    simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one,
      Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    split_ifs with hlt
    · have h1 : (j : ℝ) ≤ (i' : ℝ) := by exact_mod_cast (Nat.le_of_lt_succ hlt)
      have h2 : (j : ℝ) ≤ (i' : ℝ) + 1 := by linarith
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      ring
    · have h1 : (i' : ℝ) + 1 ≤ (j : ℝ) := by
        have : i'.1 + 1 ≤ j.1 := by omega
        exact_mod_cast this
      have h2 : (i' : ℝ) ≤ (j : ℝ) := by linarith
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      ring

private lemma Bmat_eq (m : ℕ) (i j : Fin (m + 2)) :
    ((Lmat (m + 2) * Matrix.of (fun a b : Fin (m + 2) => |(a : ℝ) - (b : ℝ)|)) * (Lmat (m + 2))ᵀ) i j =
      if i.1 = 0 ∧ j.1 = 0 then 0
      else if i.1 = 0 ∨ j.1 = 0 then 1
      else if i = j then -2
      else 0 := by
  rw [Matrix.mul_apply]
  simp_rw [Matrix.transpose_apply]
  refine Fin.cases ?_ (fun j' => ?_) j
  · rw [Finset.sum_eq_single 0]
    · rw [Lmat_mul_D_eq]
      have hL0 : Lmat (m + 2) 0 0 = 1 := by simp [Lmat]
      rw [hL0, mul_one]
      refine Fin.cases ?_ (fun i' => ?_) i <;> simp
    · intro k _ hk0
      simp [Lmat, hk0.symm]
    · intro h; exact absurd (Finset.mem_univ 0) h
  · have h_sum : (∑ k : Fin (m + 2),
        (Lmat (m + 2) * Matrix.of (fun a b : Fin (m + 2) => |(a : ℝ) - (b : ℝ)|)) i k * Lmat (m + 2) j'.succ k) =
        (Lmat (m + 2) * Matrix.of (fun a b : Fin (m + 2) => |(a : ℝ) - (b : ℝ)|)) i j'.succ * Lmat (m + 2) j'.succ j'.succ +
        (Lmat (m + 2) * Matrix.of (fun a b : Fin (m + 2) => |(a : ℝ) - (b : ℝ)|)) i j'.castSucc * Lmat (m + 2) j'.succ j'.castSucc := by
      have hne : j'.succ ≠ j'.castSucc := by
        intro h; have := congrArg Fin.val h; simp at this
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j'.succ),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩)]
      have h0 : ∑ k ∈ (Finset.univ.erase j'.succ).erase j'.castSucc,
          (Lmat (m + 2) * Matrix.of (fun a b : Fin (m + 2) => |(a : ℝ) - (b : ℝ)|)) i k * Lmat (m + 2) j'.succ k = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk
        have hk1 : j'.succ ≠ k := hk.2.symm
        have hk2 : j'.succ.1 ≠ k.1 + 1 := by
          intro h; apply hk.1; ext
          simp only [Fin.val_succ, Fin.val_castSucc] at h ⊢; omega
        have hk2' : j'.1 ≠ k.1 := fun h => hk2 (by simp [h])
        simp [Lmat, hk1, hk2']
      rw [h0, add_zero]
    rw [h_sum, Lmat_mul_D_eq, Lmat_mul_D_eq]
    have hL1 : Lmat (m + 2) j'.succ j'.succ = 1 := by simp [Lmat]
    have hL2 : Lmat (m + 2) j'.succ j'.castSucc = -1 := by
      have hne : j'.succ ≠ j'.castSucc := by
        intro h; have := congrArg Fin.val h; simp at this
      simp [Lmat, hne]
    rw [hL1, hL2, mul_one, mul_neg_one]
    refine Fin.cases ?_ (fun i' => ?_) i
    · simp
    · simp only [Fin.val_succ, Fin.val_castSucc, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        ↓reduceIte, or_self, Fin.succ_inj]
      by_cases hij : i' = j'
      · subst hij
        simp
        norm_num
      · have hne : i'.1 ≠ j'.1 := fun h => hij (Fin.ext h)
        by_cases hlt : j'.1 < i'.1
        · have h1 : j'.1 + 1 ≤ i'.1 := hlt
          have h2 : ¬ i'.1 + 1 ≤ j'.1 := by omega
          simp [show j'.1 + 1 < i'.1 + 1 by omega, show j'.1 < i'.1 + 1 by omega, hij]
        · have h1 : ¬ j'.1 + 1 < i'.1 + 1 := by omega
          have h2 : ¬ j'.1 < i'.1 + 1 := by omega
          simp [h1, h2, hij]

private lemma Umat_mul_Bmat_eq (m : ℕ) :
    Umat (m + 2) * ((Lmat (m + 2) * Matrix.of (fun a b : Fin (m + 2) => |(a : ℝ) - (b : ℝ)|)) * (Lmat (m + 2))ᵀ) =
      Cmat (m + 2) := by
  ext i j
  rw [Matrix.mul_apply]
  refine Fin.cases ?_ (fun i' => ?_) i
  · rw [Fin.sum_univ_succ]
    simp_rw [Bmat_eq]
    have hU0 : Umat (m + 2) 0 0 = 1 := by simp [Umat]
    have hUk : ∀ k : Fin (m + 1), Umat (m + 2) 0 k.succ = (1 / 2 : ℝ) := by
      intro k
      have hne : (0 : Fin (m + 2)) ≠ k.succ := (Fin.succ_ne_zero k).symm
      simp [Umat, hne]
    rw [hU0]
    simp_rw [hUk]
    refine Fin.cases ?_ (fun j' => ?_) j
    · simp [Cmat]
      ring
    · simp only [Fin.val_zero, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        ↓reduceIte, or_false, Fin.succ_inj]
      rw [Finset.sum_eq_single j']
      · simp [Cmat, (Fin.succ_ne_zero j').symm]
      · intro k _ hkj
        simp [hkj]
      · intro h; exact absurd (Finset.mem_univ j') h
  · rw [Finset.sum_eq_single i'.succ]
    · have hU : Umat (m + 2) i'.succ i'.succ = 1 := by simp [Umat]
      rw [hU, one_mul, Bmat_eq]
      refine Fin.cases ?_ (fun j' => ?_) j <;> simp [Cmat]
    · intro k _ hki
      have hne : i'.succ ≠ k := hki.symm
      simp [Umat, hne]
    · intro h; exact absurd (Finset.mem_univ i'.succ) h

/-- Unit 62: PutnamBench.putnam_1969_a2 (Putnam 1969 A2). Prove exactly this statement; do not change it. -/
theorem proof (D : (n : ℕ) → Matrix (Fin n) (Fin n) ℝ)
(hD : D = fun (n : ℕ) => λ (i : Fin n) (j : Fin n) => |(i : ℝ) - (j : ℝ)| )
: ∀ n, n ≥ 2 → (D n).det = (-1)^((n : ℤ)-1) * ((n : ℤ)-1) * 2^((n : ℤ)-2) := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  subst hD
  have h_det : (Matrix.of (fun i j : Fin (m + 2) => |(i : ℝ) - (j : ℝ)|)).det = (Cmat (m + 2)).det := by
    have h1 : (Cmat (m + 2)).det =
        (Umat (m + 2) * ((Lmat (m + 2) * Matrix.of (fun a b : Fin (m + 2) => |(a : ℝ) - (b : ℝ)|)) * (Lmat (m + 2))ᵀ)).det := by
      rw [Umat_mul_Bmat_eq]
    rw [h1, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Umat_det, Lmat_det]
    ring
  change (Matrix.of (fun i j : Fin (m + 2) => |(i : ℝ) - (j : ℝ)|)).det = _
  rw [h_det, Cmat_det]
  have h1 : ((m + 2 : ℕ) : ℤ) - 1 = (m + 1 : ℕ) := by push_cast; ring
  have h2 : ((m + 2 : ℕ) : ℤ) - 2 = (m : ℕ) := by push_cast; ring
  rw [h1, h2, zpow_natCast, zpow_natCast]
  push_cast
  have hneg : (-2 : ℝ) ^ (m + 1) = (-1 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (m + 1) := by
    rw [← mul_pow]
    ring_nf
  rw [hneg, pow_succ]
  ring

end Thsis.Unit62
