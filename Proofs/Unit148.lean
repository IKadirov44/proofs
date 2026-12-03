import Statements.PutnamBench.Putnam1987B5

open MvPolynomial Real Nat Filter Topology
open PutnamBench

namespace Thsis.Unit148

/-- Unit 148: PutnamBench.putnam_1987_b5 (Putnam 1987 B5). Prove exactly this statement; do not change it. -/
theorem proof (n : ℕ)
(npos : n > 0)
(M : Matrix (Fin (2 * n)) (Fin n) ℂ)
(hM : ∀ z : Matrix (Fin 1) (Fin (2 * n)) ℂ, z * M = 0 → (¬∀ i : Fin (2 * n), z 0 i = 0) → ∃ i : Fin (2 * n), (z 0 i).im ≠ 0)
: (∀ r : Matrix (Fin (2 * n)) (Fin 1) ℝ, ∃ w : Matrix (Fin n) (Fin 1) ℂ, ∀ i : (Fin (2 * n)), ((M * w) i 0).re = r i 0) := by
  let V := EuclideanSpace ℝ (Fin (2 * n))
  let T₀ : (Fin n → ℂ) →ₗ[ℝ] (Fin (2 * n) → ℝ) :=
    { toFun := fun w i => (∑ j : Fin n, M i j * w j).re
      map_add' := fun w₁ w₂ => by
        ext i
        simp [mul_add, Complex.add_re, Finset.sum_add_distrib]
      map_smul' := fun c w => by
        ext i
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Complex.real_smul]
        have h_eq : ∑ j : Fin n, M i j * ((c : ℂ) * w j) = (c : ℂ) * ∑ j : Fin n, M i j * w j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun j _ => by ring)
        rw [h_eq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] }
  let T : (Fin n → ℂ) →ₗ[ℝ] V :=
    (WithLp.linearEquiv 2 ℝ (Fin (2 * n) → ℝ)).symm.toLinearMap ∘ₗ T₀
  have hT_surj : Function.Surjective T := by
    by_contra h_not_surj
    have h_ne_top : LinearMap.range T ≠ ⊤ := by
      intro h_top
      apply h_not_surj
      exact LinearMap.range_eq_top.mp h_top
    have h_orth_ne_bot : (LinearMap.range T)ᗮ ≠ ⊥ := by
      intro h_bot
      exact h_ne_top (Submodule.orthogonal_eq_bot_iff.mp h_bot)
    rcases Submodule.exists_mem_ne_zero_of_ne_bot h_orth_ne_bot with ⟨z, hz_orth, hz_ne⟩
    have hz_dot : ∀ w : Fin n → ℂ, ∑ i : Fin (2 * n), z i * (∑ j : Fin n, M i j * w j).re = 0 := by
      intro w
      have h_inner : @inner ℝ V _ (T w) z = 0 := hz_orth (T w) (LinearMap.mem_range_self T w)
      rw [PiLp.inner_apply] at h_inner
      simpa [T, T₀, real_inner_eq_re_inner, mul_comm] using h_inner
    let Z : Matrix (Fin 1) (Fin (2 * n)) ℂ := Matrix.of (fun _ i => (z i : ℂ))
    have hZM : Z * M = 0 := by
      ext a j
      fin_cases a
      have h_re : ((Z * M) 0 j).re = 0 := by
        have h_dot := hz_dot (Pi.single j (1 : ℂ))
        have h_sum_eq : ∑ i : Fin (2 * n), z i * (∑ k : Fin n, M i k * (Pi.single j (1 : ℂ) : Fin n → ℂ) k).re =
            ((Z * M) 0 j).re := by
          simp only [Matrix.mul_apply, Matrix.of_apply, Z]
          rw [Complex.re_sum]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          have h_single : ∑ k : Fin n, M i k * (Pi.single j (1 : ℂ) : Fin n → ℂ) k = M i j := by
            simp [Pi.single_apply, Finset.sum_ite_eq']
          rw [h_single, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        linarith
      have h_im : ((Z * M) 0 j).im = 0 := by
        have h_dot := hz_dot (Pi.single j Complex.I)
        have h_sum_eq : ∑ i : Fin (2 * n), z i * (∑ k : Fin n, M i k * (Pi.single j Complex.I : Fin n → ℂ) k).re =
            -((Z * M) 0 j).im := by
          simp only [Matrix.mul_apply, Matrix.of_apply, Z]
          rw [Complex.im_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          have h_single : ∑ k : Fin n, M i k * (Pi.single j Complex.I : Fin n → ℂ) k = M i j * Complex.I := by
            simp [Pi.single_apply, Finset.sum_ite_eq']
          rw [h_single, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
              Complex.I_re, Complex.I_im]
          ring
        linarith
      exact Complex.ext h_re h_im
    have hZ_ne : ¬∀ i : Fin (2 * n), Z 0 i = 0 := by
      intro h_all
      apply hz_ne
      ext i
      have hi := h_all i
      dsimp [Z] at hi
      exact_mod_cast hi
    rcases hM Z hZM hZ_ne with ⟨i, hi_im⟩
    dsimp [Z] at hi_im
    simp at hi_im
  intro r
  let r' : V := (WithLp.linearEquiv 2 ℝ (Fin (2 * n) → ℝ)).symm (fun i => r i 0)
  rcases hT_surj r' with ⟨w, hw⟩
  refine ⟨Matrix.of (fun j _ => w j), fun i => ?_⟩
  have h_eq := congr_arg (fun v : V => v i) hw
  simpa [T, T₀, r', Matrix.mul_apply] using h_eq

end Thsis.Unit148
