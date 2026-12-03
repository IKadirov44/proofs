import Statements.PutnamBench.Putnam1985B6

open Set Filter Topology Real Polynomial Function
open PutnamBench

namespace Thsis.Unit141

private lemma idempotent_trace_zero_eq_zero {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP2 : P * P = P) (htr : P.trace = 0) : P = 0 := by
  let f : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) := Matrix.toLin' P
  have hf2 : f ∘ₗ f = f := by
    rw [← Matrix.toLin'_mul, hP2]
  have hf_id : ∀ x, f (f x) = f x := fun x => LinearMap.congr_fun hf2 x
  have hcompl : IsCompl (LinearMap.range f) (LinearMap.ker f) := by
    rw [isCompl_iff, disjoint_iff, codisjoint_iff]
    constructor
    · rw [eq_bot_iff]
      rintro y ⟨⟨x, rfl⟩, hy_ker⟩
      have h_ker : f x ∈ LinearMap.ker f := hy_ker
      rw [LinearMap.mem_ker] at h_ker
      rw [← hf_id x, h_ker]
      exact Submodule.zero_mem ⊥
    · rw [eq_top_iff]
      intro x _
      have hx_mem : f x ∈ LinearMap.range f := LinearMap.mem_range_self f x
      have hx_ker : x - f x ∈ LinearMap.ker f := by
        rw [LinearMap.mem_ker, map_sub, hf_id x, sub_self]
      have h_eq : f x + (x - f x) = x := by abel
      rw [← h_eq]
      exact Submodule.add_mem_sup hx_mem hx_ker
  let e := Submodule.prodEquivOfIsCompl (LinearMap.range f) (LinearMap.ker f) hcompl
  let b₁ := Module.finBasis ℝ (LinearMap.range f)
  let b₂ := Module.finBasis ℝ (LinearMap.ker f)
  let b := (b₁.prod b₂).map e
  have hb_inl : ∀ i, b (Sum.inl i) = (b₁ i : Fin n → ℝ) := by
    intro i
    simp [b, e, Module.Basis.map_apply, Module.Basis.prod_apply]
  have hb_inr : ∀ j, b (Sum.inr j) = (b₂ j : Fin n → ℝ) := by
    intro j
    simp [b, e, Module.Basis.map_apply, Module.Basis.prod_apply]
  have hf_inl : ∀ i, f (b (Sum.inl i)) = b (Sum.inl i) := by
    intro i
    rw [hb_inl i]
    rcases (b₁ i).2 with ⟨x, hx⟩
    rw [← hx, hf_id x]
  have hf_inr : ∀ j, f (b (Sum.inr j)) = 0 := by
    intro j
    rw [hb_inr j]
    exact (b₂ j).2
  have h_tr_f : LinearMap.trace ℝ (Fin n → ℝ) f =
      (Module.finrank ℝ (LinearMap.range f) : ℝ) := by
    rw [LinearMap.trace_eq_matrix_trace ℝ b f, Matrix.trace, Fintype.sum_sum_type]
    have h_l : ∑ i, (LinearMap.toMatrix b b f).diag (Sum.inl i) =
        (Module.finrank ℝ (LinearMap.range f) : ℝ) := by
      have h_term : ∀ i, (LinearMap.toMatrix b b f) (Sum.inl i) (Sum.inl i) = 1 := by
        intro i
        rw [LinearMap.toMatrix_apply, hf_inl i, Module.Basis.repr_self,
            Finsupp.single_eq_same]
      simp [h_term]
    have h_r : ∑ j, (LinearMap.toMatrix b b f).diag (Sum.inr j) = 0 := by
      have h_term : ∀ j, (LinearMap.toMatrix b b f) (Sum.inr j) (Sum.inr j) = 0 := by
        intro j
        rw [LinearMap.toMatrix_apply, hf_inr j, map_zero,
            Finsupp.coe_zero, Pi.zero_apply]
      simp [h_term]
    rw [h_l, h_r, add_zero]
  have h_tr_P : LinearMap.trace ℝ (Fin n → ℝ) f = P.trace := by
    let b₀ := Pi.basisFun ℝ (Fin n)
    rw [LinearMap.trace_eq_matrix_trace ℝ b₀ f]
    congr 1
    ext i j
    simp [b₀, f, Matrix.toLin'_apply]
  have h_finrank_zero : Module.finrank ℝ (LinearMap.range f) = 0 := by
    have h0 : (Module.finrank ℝ (LinearMap.range f) : ℝ) = 0 := by
      rw [← h_tr_f, h_tr_P, htr]
    exact_mod_cast h0
  have h_range_bot : LinearMap.range f = ⊥ :=
    Submodule.finrank_eq_zero.mp h_finrank_zero
  have hf_zero : f = 0 := by
    apply LinearMap.ext
    intro x
    have hx : f x ∈ LinearMap.range f := LinearMap.mem_range_self f x
    rw [h_range_bot, Submodule.mem_bot] at hx
    exact hx
  exact Matrix.toLin'.injective (by rw [map_zero]; exact hf_zero)

/-- Unit 141: PutnamBench.putnam_1985_b6 (Putnam 1985 B6). Prove exactly this statement; do not change it. -/
theorem proof (n : ℕ)
(npos : n > 0)
(G : Finset (Matrix (Fin n) (Fin n) ℝ))
(groupG : (∀ g ∈ G, ∀ h ∈ G, g * h ∈ G) ∧ 1 ∈ G ∧ (∀ g ∈ G, ∃ h ∈ G, g * h = 1))
(hG : ∑ M ∈ G, Matrix.trace M = 0)
: (∑ M ∈ G, M = 0) := by
  rcases groupG with ⟨h_mul, h_one, h_inv⟩
  let S : Matrix (Fin n) (Fin n) ℝ := ∑ M ∈ G, M
  have h_left_mul : ∀ g ∈ G, g * S = S := by
    intro g hg
    dsimp [S]
    rw [Finset.mul_sum]
    rcases h_inv g hg with ⟨g_inv, hg_inv, h_gg⟩
    have h_inv_g : g_inv * g = 1 := mul_eq_one_comm.mp h_gg
    refine Finset.sum_bij (fun M _ => g * M) ?_ ?_ ?_ ?_
    · intro M hM
      exact h_mul g hg M hM
    · intro M₁ hM₁ M₂ hM₂ heq
      have h1 : g_inv * (g * M₁) = g_inv * (g * M₂) := congr_arg (g_inv * ·) heq
      simpa [← mul_assoc, h_inv_g] using h1
    · intro M hM
      refine ⟨g_inv * M, h_mul g_inv hg_inv M hM, ?_⟩
      simp [← mul_assoc, h_gg]
    · intro _ _
      rfl
  have hS2 : S * S = (G.card : ℝ) • S := by
    calc S * S = (∑ g ∈ G, g) * S := rfl
      _ = ∑ g ∈ G, g * S := Finset.sum_mul G (fun g => g) S
      _ = ∑ _g ∈ G, S := Finset.sum_congr rfl (fun g hg => h_left_mul g hg)
      _ = G.card • S := Finset.sum_const S
      _ = (G.card : ℝ) • S := (Nat.cast_smul_eq_nsmul ℝ G.card S).symm
  have hG_pos : (0 : ℝ) < (G.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨1, h_one⟩
  let P : Matrix (Fin n) (Fin n) ℝ := (G.card : ℝ)⁻¹ • S
  have hP2 : P * P = P := by
    dsimp [P]
    rw [Matrix.smul_mul, Matrix.mul_smul, hS2, smul_smul, smul_smul]
    congr 1
    field_simp
  have hPtr : P.trace = 0 := by
    dsimp [P, S]
    rw [Matrix.trace_smul, Matrix.trace_sum, hG, smul_zero]
  have hP0 : P = 0 := idempotent_trace_zero_eq_zero hP2 hPtr
  have hS0 : S = 0 := by
    have h1 : (G.card : ℝ) • P = S := by
      dsimp [P]
      rw [smul_smul, mul_inv_cancel₀ hG_pos.ne', one_smul]
    rw [← h1, hP0, smul_zero]
  exact hS0

end Thsis.Unit141
