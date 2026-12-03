import Statements.PutnamBench.Putnam1993B5

open PutnamBench Matrix

namespace Thsis.Unit172

private lemma odd_sq_zmod8 {k : ℤ} (hk : Odd k) : (k ^ 2 : ZMod 8) = 1 := by
  rcases hk with ⟨m, rfl⟩
  rcases Int.even_or_odd m with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · have h : ((2 * (t + t) + 1 : ℤ) ^ 2 : ZMod 8) = ((1 + 8 * (2 * t ^ 2 + t) : ℤ) : ZMod 8) := by
      push_cast; ring
    rw [h]
    push_cast
    simp [show (8 : ZMod 8) = 0 by decide]
  · have h : ((2 * (2 * t + 1) + 1 : ℤ) ^ 2 : ZMod 8) = ((1 + 8 * (2 * t ^ 2 + 3 * t + 1) : ℤ) : ZMod 8) := by
      push_cast; ring
    rw [h]
    push_cast
    simp [show (8 : ZMod 8) = 0 by decide]

/-- Unit 172: PutnamBench.putnam_1993_b5 (Putnam 1993 B5). Prove exactly this statement; do not change it. -/
theorem proof :
  ¬∃ p : Fin 4 → (EuclideanSpace ℝ (Fin 2)),
    ∀ i j, i ≠ j →
      (∃ n : ℤ, dist (p i) (p j) = n ∧ Odd n) := by
  rintro ⟨p, hp⟩
  have hd_exists : ∀ i j : Fin 4, ∃ n : ℤ, dist (p i) (p j) = n ∧ (i ≠ j → Odd n) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      exact ⟨0, by simp, fun h => absurd rfl h⟩
    · obtain ⟨n, hn, hodd⟩ := hp i j hij
      exact ⟨n, hn, fun _ => hodd⟩
  choose d hd_dist hd_odd using hd_exists
  let v : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun i => p i.succ - p 0
  have h_not_li : ¬ LinearIndependent ℝ v := by
    intro hli
    have hle := hli.fintype_card_le_finrank
    have hrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
    rw [Fintype.card_fin, hrank] at hle
    omega
  rw [Fintype.linearIndependent_iff] at h_not_li
  push Not at h_not_li
  obtain ⟨c, hsum, hc_ne⟩ := h_not_li
  have hc_ne' : c ≠ 0 := by
    intro h
    obtain ⟨i, hi⟩ := hc_ne
    exact hi (congr_fun h i)
  let M : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of fun i j =>
    if i = j then 2 * (d 0 i.succ) ^ 2
    else (d 0 i.succ) ^ 2 + (d 0 j.succ) ^ 2 - (d i.succ j.succ) ^ 2
  have hM_real : ∀ i j : Fin 3, ((M i j : ℤ) : ℝ) = 2 * @inner ℝ _ _ (v i) (v j) := by
    intro i j
    dsimp [M]
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl]
      have h_norm : @inner ℝ _ _ (v i) (v i) = (dist (p 0) (p i.succ)) ^ 2 := by
        rw [real_inner_self_eq_norm_sq, dist_comm, dist_eq_norm]
      rw [h_norm, hd_dist 0 i.succ]
      push_cast
      ring
    · rw [if_neg hij]
      have h_pol : 2 * @inner ℝ _ _ (v i) (v j) =
          ‖v i‖ ^ 2 + ‖v j‖ ^ 2 - ‖v i - v j‖ ^ 2 := by
        have h1 := norm_sub_sq_real (v i) (v j)
        linarith
      have hvi : ‖v i‖ = dist (p 0) (p i.succ) := by
        rw [dist_comm, dist_eq_norm]
      have hvj : ‖v j‖ = dist (p 0) (p j.succ) := by
        rw [dist_comm, dist_eq_norm]
      have hvij : ‖v i - v j‖ = dist (p i.succ) (p j.succ) := by
        have : v i - v j = p i.succ - p j.succ := by
          dsimp [v]; abel
        rw [this, dist_eq_norm]
      rw [h_pol, hvi, hvj, hvij, hd_dist 0 i.succ, hd_dist 0 j.succ, hd_dist i.succ j.succ]
      push_cast
      ring
  have h_mulVec : (M.map (Int.cast : ℤ → ℝ)) *ᵥ c = 0 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply]
    calc ∑ j : Fin 3, ((M i j : ℤ) : ℝ) * c j
        = ∑ j : Fin 3, 2 * @inner ℝ _ _ (v i) (c j • v j) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hM_real i j, real_inner_smul_right]
          ring
      _ = 2 * @inner ℝ _ _ (v i) (∑ j : Fin 3, c j • v j) := by
          rw [← Finset.mul_sum, inner_sum]
      _ = 0 := by rw [hsum, inner_zero_right, mul_zero]
  have h_det_zero : M.det = 0 := by
    have h_real_det : (M.map (Int.cast : ℤ → ℝ)).det = 0 := by
      have h_adj : ((M.map (Int.cast : ℤ → ℝ)).det) • c = 0 := by
        calc ((M.map (Int.cast : ℤ → ℝ)).det) • c
            = ((M.map (Int.cast : ℤ → ℝ)).det • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ c := by
              rw [smul_mulVec, one_mulVec]
          _ = ((M.map (Int.cast : ℤ → ℝ)).adjugate * (M.map (Int.cast : ℤ → ℝ))) *ᵥ c := by
              rw [Matrix.adjugate_mul]
          _ = (M.map (Int.cast : ℤ → ℝ)).adjugate *ᵥ ((M.map (Int.cast : ℤ → ℝ)) *ᵥ c) := by
              rw [Matrix.mulVec_mulVec]
          _ = 0 := by rw [h_mulVec, Matrix.mulVec_zero]
      exact (smul_eq_zero.mp h_adj).resolve_right hc_ne'
    have h_cast : (M.det : ℝ) = (M.map (Int.cast : ℤ → ℝ)).det := by
      change (Int.castRingHom ℝ) M.det = ((Int.castRingHom ℝ).mapMatrix M).det
      exact RingHom.map_det (Int.castRingHom ℝ) M
    rw [h_real_det] at h_cast
    exact_mod_cast h_cast
  have h_mod8 : M.map (Int.cast : ℤ → ZMod 8) = !![2, 1, 1; 1, 2, 1; 1, 1, 2] := by
    ext i j
    simp only [Matrix.map_apply, M, Matrix.of_apply]
    have h0i : ((d 0 i.succ : ℤ) : ZMod 8) ^ 2 = 1 := by
      exact_mod_cast odd_sq_zmod8 (hd_odd 0 i.succ (Fin.succ_ne_zero _).symm)
    have h0j : ((d 0 j.succ : ℤ) : ZMod 8) ^ 2 = 1 := by
      exact_mod_cast odd_sq_zmod8 (hd_odd 0 j.succ (Fin.succ_ne_zero _).symm)
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl]
      push_cast
      rw [h0i]
      fin_cases i <;> decide
    · rw [if_neg hij]
      have hij' : i.succ ≠ j.succ := fun h => hij (Fin.succ_inj.mp h)
      have hij_sq : ((d i.succ j.succ : ℤ) : ZMod 8) ^ 2 = 1 := by
        exact_mod_cast odd_sq_zmod8 (hd_odd i.succ j.succ hij')
      push_cast
      rw [h0i, h0j, hij_sq]
      fin_cases i <;> fin_cases j <;> simp_all <;> decide
  have h_det_zmod : (M.det : ZMod 8) = 4 := by
    have h1 : (M.det : ZMod 8) = (M.map (Int.cast : ℤ → ZMod 8)).det := by
      change (Int.castRingHom (ZMod 8)) M.det = ((Int.castRingHom (ZMod 8)).mapMatrix M).det
      exact RingHom.map_det (Int.castRingHom (ZMod 8)) M
    rw [h1, h_mod8]
    decide
  rw [h_det_zero] at h_det_zmod
  exact absurd h_det_zmod (by decide)

end Thsis.Unit172
