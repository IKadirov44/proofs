import Statements.PutnamBench.Putnam1992B6

open Topology Filter Nat Function Polynomial
open PutnamBench

namespace Thsis.Unit165

private lemma neg_not_mem {n : ℕ} {M : Set (Matrix (Fin n) (Fin n) ℝ)}
    (h1 : 1 ∈ M) (h2 : ∀ A ∈ M, ∀ B ∈ M, Xor' (A * B ∈ M) (-A * B ∈ M))
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A ∈ M) : -A ∉ M := by
  have h := h2 1 h1 A hA
  rcases h with ⟨hpos, hneg⟩ | ⟨_, hnot⟩
  · simpa using hneg
  · exfalso; exact hnot (by simpa using hA)

private lemma zero_not_mem {n : ℕ} {M : Set (Matrix (Fin n) (Fin n) ℝ)}
    (h2 : ∀ A ∈ M, ∀ B ∈ M, Xor' (A * B ∈ M) (-A * B ∈ M)) :
    (0 : Matrix (Fin n) (Fin n) ℝ) ∉ M := by
  intro h0
  have h := h2 0 h0 0 h0
  rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> simp_all

private lemma sq_eq_one_or_neg_one {n : ℕ} {M : Set (Matrix (Fin n) (Fin n) ℝ)}
    (h2 : ∀ A ∈ M, ∀ B ∈ M, Xor' (A * B ∈ M) (-A * B ∈ M))
    (h3 : ∀ A ∈ M, ∀ B ∈ M, (A * B = B * A) ∨ (A * B = -B * A))
    (h4 : ∀ A ∈ M, A ≠ 1 → ∃ B ∈ M, A * B = -B * A)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A ∈ M) :
    A * A = 1 ∨ A * A = -1 := by
  have h_comm : ∀ B ∈ M, (A * A) * B = B * (A * A) := by
    intro B hB
    rcases h3 A hA B hB with hAB | hAB
    · calc (A * A) * B = A * (A * B) := mul_assoc A A B
        _ = A * (B * A) := by rw [hAB]
        _ = (A * B) * A := (mul_assoc A B A).symm
        _ = (B * A) * A := by rw [hAB]
        _ = B * (A * A) := mul_assoc B A A
    · calc (A * A) * B = A * (A * B) := mul_assoc A A B
        _ = A * (-B * A) := by rw [hAB]
        _ = -(A * B) * A := by simp [mul_assoc]
        _ = -(-B * A) * A := by rw [hAB]
        _ = B * (A * A) := by simp [mul_assoc]
  have hAA := h2 A hA A hA
  rcases hAA with ⟨hpos, _⟩ | ⟨hneg, _⟩
  · left
    by_contra hne
    obtain ⟨B, hB, hBC⟩ := h4 (A * A) hpos hne
    have hc := h_comm B hB
    rw [hBC] at hc
    have hB0 : B * (A * A) = 0 := by
      have : (2 : ℝ) • (B * (A * A)) = 0 := by
        calc (2 : ℝ) • (B * (A * A)) = B * (A * A) + B * (A * A) := two_smul _ _
          _ = -(B * (A * A)) + B * (A * A) := by conv_lhs => lhs; rw [← hc, neg_mul]
          _ = 0 := neg_add_cancel _
      exact (smul_eq_zero.mp this).resolve_left (by norm_num)
    have hB0' : B * (A * A) = 0 := hB0
    have hBA := h2 B hB (A * A) hpos
    rw [hB0', neg_mul, hB0', neg_zero] at hBA
    have h0M : (0 : Matrix (Fin n) (Fin n) ℝ) ∈ M := by
      rcases hBA with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h
    exact zero_not_mem h2 h0M
  · right
    have hneg_eq : -(A * A) = 1 := by
      by_contra hne
      obtain ⟨B, hB, hBC⟩ := h4 (-A * A) hneg (by simpa [neg_mul] using hne)
      have hc : (-A * A) * B = B * (-A * A) := by
        simp [neg_mul, mul_neg, h_comm B hB]
      rw [hBC] at hc
      have hB0 : B * (-A * A) = 0 := by
        have : (2 : ℝ) • (B * (-A * A)) = 0 := by
          calc (2 : ℝ) • (B * (-A * A)) = B * (-A * A) + B * (-A * A) := two_smul _ _
            _ = -(B * (-A * A)) + B * (-A * A) := by conv_lhs => lhs; rw [← hc, neg_mul]
            _ = 0 := neg_add_cancel _
        exact (smul_eq_zero.mp this).resolve_left (by norm_num)
      have hBA := h2 B hB (-A * A) hneg
      rw [hB0, neg_mul, hB0, neg_zero] at hBA
      have h0M : (0 : Matrix (Fin n) (Fin n) ℝ) ∈ M := by
        rcases hBA with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h
      exact zero_not_mem h2 h0M
    simpa [neg_eq_iff_eq_neg] using hneg_eq

/-- Unit 165: PutnamBench.putnam_1992_b6 (Putnam 1992 B6). Prove exactly this statement; do not change it. -/
theorem proof (n : ℕ)
  (npos : 0 < n)
  (M : Set (Matrix (Fin n) (Fin n) ℝ))
  (h1 : 1 ∈ M)
  (h2 : ∀ A ∈ M, ∀ B ∈ M, Xor' (A * B ∈ M) (-A * B ∈ M))
  (h3 : ∀ A ∈ M, ∀ B ∈ M, (A * B = B * A) ∨ (A * B = -B * A))
  (h4 : ∀ A ∈ M, A ≠ 1 → ∃ B ∈ M, A * B = -B * A) :
  M.encard ≤ n ^ 2 := by
  classical
  have h1_ne_0 : (1 : Matrix (Fin n) (Fin n) ℝ) ≠ 0 := by
    intro h
    have h00 := congr_fun (congr_fun h ⟨0, npos⟩) ⟨0, npos⟩
    simp at h00
  have h_no_rel : ∀ k : ℕ, 1 ≤ k →
      ¬ ∃ (s : Finset (Matrix (Fin n) (Fin n) ℝ)),
        s.card = k ∧ (↑s ⊆ M) ∧ ∃ c : Matrix (Fin n) (Fin n) ℝ → ℝ,
          (∑ A ∈ s, c A • A = 0) ∧ (∀ A ∈ s, c A ≠ 0) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk ⟨s, hcard, hsM, c, hsum, hc⟩
      by_cases hk1 : k = 1
      · subst hk1
        rw [Finset.card_eq_one] at hcard
        rcases hcard with ⟨A, rfl⟩
        simp only [Finset.sum_singleton] at hsum
        have hA0 : A = 0 := (smul_eq_zero.mp hsum).resolve_left (hc A (Finset.mem_singleton_self A))
        have hAM : A ∈ M := hsM (Finset.mem_singleton_self A)
        rw [hA0] at hAM
        exact zero_not_mem h2 hAM
      · have hk2 : 2 ≤ k := by omega
        have hs_ne : s.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨A₁, hA₁s⟩ := hs_ne
        have hA₁M : A₁ ∈ M := hsM hA₁s
        have hA₁_sq := sq_eq_one_or_neg_one h2 h3 h4 hA₁M
        let f : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ :=
          fun A => if A₁ * A ∈ M then A₁ * A else -(A₁ * A)
        let ε : Matrix (Fin n) (Fin n) ℝ → ℝ :=
          fun A => if A₁ * A ∈ M then 1 else -1
        have hfM : ∀ A ∈ s, f A ∈ M := by
          intro A hA
          dsimp [f]
          split_ifs with hpos
          · exact hpos
          · rcases h2 A₁ hA₁M A (hsM hA) with ⟨h, _⟩ | ⟨h, _⟩
            · exact absurd h hpos
            · simpa [neg_mul] using h
        have hεf : ∀ A ∈ s, ε A • f A = A₁ * A := by
          intro A _
          dsimp [f, ε]
          split_ifs <;> simp
        have hf_inj : Set.InjOn f ↑s := by
          intro A hA B hB hAB
          have hAM : A ∈ M := hsM hA
          have hBM : B ∈ M := hsM hB
          have h_pm : A₁ * A = A₁ * B ∨ A₁ * A = -(A₁ * B) := by
            dsimp [f] at hAB
            split_ifs at hAB
            · left; exact hAB
            · right; exact hAB
            · right; exact neg_eq_iff_eq_neg.mp hAB
            · left; exact neg_inj.mp hAB
          have hAB_pm : A = B ∨ A = -B := by
            rcases h_pm with h | h
            · left
              have := congr_arg (fun X => A₁ * X) h
              simp only [← mul_assoc] at this
              rcases hA₁_sq with hsq | hsq
              · simpa [hsq] using this
              · simpa [hsq, neg_mul] using this
            · right
              have := congr_arg (fun X => A₁ * X) h
              simp only [← mul_assoc, mul_neg] at this
              rcases hA₁_sq with hsq | hsq
              · simpa [hsq] using this
              · simpa [hsq, neg_mul, neg_eq_iff_eq_neg] using this
          rcases hAB_pm with h | h
          · exact h
          · exfalso
            rw [h] at hAM
            exact neg_not_mem h1 h2 hBM hAM
        have hfA₁ : f A₁ = 1 := by
          dsimp [f]
          rcases hA₁_sq with hsq | hsq
          · rw [if_pos (by simpa [hsq] using h1), hsq]
          · have hnot : A₁ * A₁ ∉ M := by
              rw [hsq]
              exact neg_not_mem h1 h2 h1
            rw [if_neg hnot, hsq, neg_neg]
        let s' : Finset (Matrix (Fin n) (Fin n) ℝ) := s.image f
        have hs'_card : s'.card = k := by
          rw [Finset.card_image_of_injOn hf_inj, hcard]
        have hs'M : ↑s' ⊆ M := by
          intro B hB
          rcases Finset.mem_image.mp hB with ⟨A, hAs, rfl⟩
          exact hfM A hAs
        have h1s' : (1 : Matrix (Fin n) (Fin n) ℝ) ∈ s' :=
          Finset.mem_image.mpr ⟨A₁, hA₁s, hfA₁⟩
        let g : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ :=
          fun B => if h : B ∈ s' then (Finset.mem_image.mp h).choose else 1
        have hg_mem : ∀ B ∈ s', g B ∈ s ∧ f (g B) = B := by
          intro B hB
          dsimp [g]
          rw [dif_pos hB]
          exact (Finset.mem_image.mp hB).choose_spec
        let c' : Matrix (Fin n) (Fin n) ℝ → ℝ := fun B => ε (g B) * c (g B)
        have hc' : ∀ B ∈ s', c' B ≠ 0 := by
          intro B hB
          have hg := (hg_mem B hB).1
          dsimp [c', ε]
          split_ifs <;> simp [hc _ hg]
        have hsum' : ∑ B ∈ s', c' B • B = 0 := by
          have h_mul_sum : ∑ A ∈ s, (ε A * c A) • f A = 0 := by
            calc ∑ A ∈ s, (ε A * c A) • f A
                = ∑ A ∈ s, c A • (ε A • f A) := by
                  refine Finset.sum_congr rfl fun A _ => ?_
                  rw [mul_comm, mul_smul]
              _ = ∑ A ∈ s, c A • (A₁ * A) := by
                  refine Finset.sum_congr rfl fun A hA => ?_
                  rw [hεf A hA]
              _ = A₁ * (∑ A ∈ s, c A • A) := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun A _ => ?_
                  simp
              _ = 0 := by rw [hsum, mul_zero]
          rw [← h_mul_sum, Finset.sum_image hf_inj]
          refine Finset.sum_congr rfl fun A hA => ?_
          have h_g_eq : g (f A) = A := by
            apply hf_inj (hg_mem (f A) (Finset.mem_image_of_mem f hA)).1 hA
            exact (hg_mem (f A) (Finset.mem_image_of_mem f hA)).2
          simp only [c', h_g_eq]
        -- Now s' has card k ≥ 2 and 1 ∈ s', so there exists B₂ ∈ s' with B₂ ≠ 1
        have h_exists_B2 : ∃ B₂ ∈ s', B₂ ≠ 1 := by
          by_contra h_all
          push Not at h_all
          have hs'_sub : s' ⊆ {1} := fun B hB => Finset.mem_singleton.mpr (h_all B hB)
          have := Finset.card_le_card hs'_sub
          rw [Finset.card_singleton, hs'_card] at this
          omega
        obtain ⟨B₂, hB₂s', hB₂ne1⟩ := h_exists_B2
        obtain ⟨C, hCM, hB₂C⟩ := h4 B₂ (hs'M hB₂s') hB₂ne1
        have hC_sq := sq_eq_one_or_neg_one h2 h3 h4 hCM
        let δ : Matrix (Fin n) (Fin n) ℝ → ℝ := fun B => if B * C = C * B then 1 else -1
        have h_conj : ∀ B ∈ s', C * B * C = (δ B * (if C * C = 1 then 1 else -1)) • B := by
          intro B hB
          have hBM : B ∈ M := hs'M hB
          dsimp [δ]
          rcases h3 B hBM C hCM with hBC | hBC
          · rw [if_pos hBC]
            calc C * B * C = (C * B) * C := rfl
              _ = (B * C) * C := by rw [hBC]
              _ = B * (C * C) := mul_assoc B C C
              _ = (1 * (if C * C = 1 then (1 : ℝ) else -1)) • B := by
                rcases hC_sq with hsq | hsq
                · rw [if_pos hsq, hsq, mul_one, one_mul, one_smul]
                · rw [if_neg (by rw [hsq]; intro h; exact h1_ne_0 (by
                    have : (2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) = 0 := by
                      calc (2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) = 1 + 1 := two_smul _ _
                        _ = -1 + 1 := by conv_lhs => lhs; rw [← h]
                        _ = 0 := neg_add_cancel _
                    exact (smul_eq_zero.mp this).resolve_left (by norm_num))), hsq, mul_neg, mul_one, one_mul, neg_one_smul]
          · have hnot : ¬ (B * C = C * B) := by
              intro h_eq
              rw [hBC] at h_eq
              have hCB0 : C * B = 0 := by
                have : (2 : ℝ) • (C * B) = 0 := by
                  calc (2 : ℝ) • (C * B) = C * B + C * B := two_smul _ _
                    _ = -(C * B) + C * B := by conv_lhs => lhs; rw [← h_eq, neg_mul]
                    _ = 0 := neg_add_cancel _
                exact (smul_eq_zero.mp this).resolve_left (by norm_num)
              have h_B0 : B = 0 := by
                have := congr_arg (fun X => C * X) hCB0
                simp only [← mul_assoc, mul_zero] at this
                rcases hC_sq with hsq | hsq
                · simpa [hsq] using this
                · simpa [hsq, neg_mul] using this
              rw [h_B0] at hBM
              exact zero_not_mem h2 hBM
            rw [if_neg hnot]
            calc C * B * C = C * (B * C) := mul_assoc C B C
              _ = C * (-C * B) := by rw [hBC]
              _ = -((C * C) * B) := by simp [mul_assoc]
              _ = (-1 * (if C * C = 1 then (1 : ℝ) else -1)) • B := by
                rcases hC_sq with hsq | hsq
                · rw [if_pos hsq, hsq, one_mul, neg_one_mul, neg_one_smul]
                · rw [if_neg (by rw [hsq]; intro h; exact h1_ne_0 (by
                    have : (2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) = 0 := by
                      calc (2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) = 1 + 1 := two_smul _ _
                        _ = -1 + 1 := by conv_lhs => lhs; rw [← h]
                        _ = 0 := neg_add_cancel _
                    exact (smul_eq_zero.mp this).resolve_left (by norm_num))), hsq, neg_mul, one_mul, neg_neg, neg_one_mul, neg_neg, one_smul]
        let η : ℝ := if C * C = 1 then 1 else -1
        have hsum_conj : ∑ B ∈ s', (δ B * c' B) • B = 0 := by
          have h0 : ∑ B ∈ s', (η * (δ B * c' B)) • B = 0 := by
            calc ∑ B ∈ s', (η * (δ B * c' B)) • B
                = ∑ B ∈ s', c' B • ((δ B * η) • B) := by
                  refine Finset.sum_congr rfl fun B _ => ?_
                  rw [smul_smul]; congr 1; ring
              _ = ∑ B ∈ s', c' B • (C * B * C) := by
                  refine Finset.sum_congr rfl fun B hB => ?_
                  rw [h_conj B hB]
              _ = C * (∑ B ∈ s', c' B • B) * C := by
                  rw [Finset.mul_sum, Finset.sum_mul]
                  refine Finset.sum_congr rfl fun B _ => ?_
                  simp [mul_assoc]
              _ = 0 := by rw [hsum', mul_zero, zero_mul]
          have hη : η ≠ 0 := by dsimp [η]; split_ifs <;> norm_num
          have h1' : η • (∑ B ∈ s', (δ B * c' B) • B) = 0 := by
            rw [Finset.smul_sum]
            simpa [smul_smul] using h0
          exact (smul_eq_zero.mp h1').resolve_left hη
        have hsum_add : ∑ B ∈ s', ((1 + δ B) * c' B) • B = 0 := by
          calc ∑ B ∈ s', ((1 + δ B) * c' B) • B
              = ∑ B ∈ s', (c' B • B + (δ B * c' B) • B) := by
                refine Finset.sum_congr rfl fun B _ => ?_
                rw [add_mul, one_mul, add_smul]
            _ = ∑ B ∈ s', c' B • B + ∑ B ∈ s', (δ B * c' B) • B := Finset.sum_add_distrib
            _ = 0 := by rw [hsum', hsum_conj, add_zero]
        let s'' : Finset (Matrix (Fin n) (Fin n) ℝ) := s'.filter (fun B => B * C = C * B)
        have h1_mem_s'' : (1 : Matrix (Fin n) (Fin n) ℝ) ∈ s'' :=
          Finset.mem_filter.mpr ⟨h1s', by simp⟩
        have hB₂_not_mem_s'' : B₂ ∉ s'' := by
          intro hmem
          have h_eq := (Finset.mem_filter.mp hmem).2
          rw [hB₂C] at h_eq
          have hCB0 : C * B₂ = 0 := by
            have : (2 : ℝ) • (C * B₂) = 0 := by
              calc (2 : ℝ) • (C * B₂) = C * B₂ + C * B₂ := two_smul _ _
                _ = -(C * B₂) + C * B₂ := by conv_lhs => lhs; rw [← h_eq, neg_mul]
                _ = 0 := neg_add_cancel _
            exact (smul_eq_zero.mp this).resolve_left (by norm_num)
          have hB₂0 : B₂ = 0 := by
            have := congr_arg (fun X => C * X) hCB0
            simp only [← mul_assoc, mul_zero] at this
            rcases hC_sq with hsq | hsq
            · simpa [hsq] using this
            · simpa [hsq, neg_mul] using this
          rw [hB₂0] at hB₂s'
          exact zero_not_mem h2 (hs'M hB₂s')
        have hs''_lt : s''.card < k := by
          rw [← hs'_card]
          exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨Finset.filter_subset _ _, fun h_eq => hB₂_not_mem_s'' (h_eq ▸ hB₂s')⟩)
        have hs''_pos : 1 ≤ s''.card := Finset.card_pos.mpr ⟨1, h1_mem_s''⟩
        have hsum_s'' : ∑ B ∈ s'', (2 * c' B) • B = 0 := by
          rw [← hsum_add]
          rw [← Finset.sum_filter_add_sum_filter_not s' (fun B => B * C = C * B)]
          have h_not : ∑ B ∈ s'.filter (fun B => ¬(B * C = C * B)), ((1 + δ B) * c' B) • B = 0 := by
            refine Finset.sum_eq_zero fun B hB => ?_
            have hnot := (Finset.mem_filter.mp hB).2
            simp [δ, hnot]
          rw [h_not, add_zero]
          refine Finset.sum_congr rfl fun B hB => ?_
          have hpos := (Finset.mem_filter.mp hB).2
          simp [δ, hpos]; norm_num
        exact ih s''.card hs''_lt hs''_pos
          ⟨s'', rfl, fun B hB => hs'M (Finset.filter_subset _ _ hB),
           fun B => 2 * c' B, hsum_s'', fun B hB => mul_ne_zero (by norm_num) (hc' B (Finset.filter_subset _ _ hB))⟩
  -- Now M cannot have any finite subset of size > n^2, because any finite subset of M is linearly independent!
  by_contra h_gt
  push Not at h_gt
  have h_exists_fin : ∃ (s : Finset (Matrix (Fin n) (Fin n) ℝ)), ↑s ⊆ M ∧ n ^ 2 < s.card := by
    by_cases hM_fin : M.Finite
    · refine ⟨hM_fin.toFinset, by simp, ?_⟩
      rw [hM_fin.encard_eq_coe_toFinset_card] at h_gt
      exact_mod_cast h_gt
    · obtain ⟨s, hsM, hscard⟩ := Set.Infinite.exists_subset_card_eq hM_fin (n ^ 2 + 1)
      exact ⟨s, hsM, by omega⟩
  obtain ⟨s, hsM, hscard⟩ := h_exists_fin
  have h_lin_indep : LinearIndependent ℝ (fun A : s => (A : Matrix (Fin n) (Fin n) ℝ)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hsum
    by_contra h_ne
    push Not at h_ne
    obtain ⟨A₀, hA₀⟩ := h_ne
    let c_ext : Matrix (Fin n) (Fin n) ℝ → ℝ := fun A => if h : A ∈ s then c ⟨A, h⟩ else 0
    let s₀ : Finset (Matrix (Fin n) (Fin n) ℝ) := s.filter (fun A => c_ext A ≠ 0)
    have hA₀_mem : (A₀ : Matrix (Fin n) (Fin n) ℝ) ∈ s₀ := by
      rw [Finset.mem_filter]
      exact ⟨A₀.2, by simpa [c_ext, A₀.2] using hA₀⟩
    have hs₀_pos : 1 ≤ s₀.card := Finset.card_pos.mpr ⟨_, hA₀_mem⟩
    have hsum₀ : ∑ A ∈ s₀, c_ext A • A = 0 := by
      have h_eq : ∑ A ∈ s, c_ext A • A = ∑ A : s, c A • (A : Matrix (Fin n) (Fin n) ℝ) := by
        rw [← Finset.sum_coe_sort s]
        refine Finset.sum_congr rfl fun A _ => ?_
        simp [c_ext, A.2]
      rw [hsum] at h_eq
      rw [← h_eq, ← Finset.sum_filter_add_sum_filter_not s (fun A => c_ext A ≠ 0)]
      have h_zero : ∑ A ∈ s.filter (fun A => ¬(c_ext A ≠ 0)), c_ext A • A = 0 := by
        refine Finset.sum_eq_zero fun A hA => ?_
        have hnot := (Finset.mem_filter.mp hA).2
        push Not at hnot
        simp [hnot]
      rw [h_zero, add_zero]
    exact h_no_rel s₀.card hs₀_pos
      ⟨s₀, rfl, fun A hA => hsM (Finset.filter_subset _ _ hA), c_ext, hsum₀,
       fun A hA => (Finset.mem_filter.mp hA).2⟩
  have h_le := h_lin_indep.fintype_card_le_finrank
  have h_finrank : Module.finrank ℝ (Matrix (Fin n) (Fin n) ℝ) = n ^ 2 := by
    rw [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self]
    ring
  rw [Fintype.card_coe, h_finrank] at h_le
  omega

end Thsis.Unit165
