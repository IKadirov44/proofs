import Statements.PutnamBench.Putnam1978A2

open PutnamBench

namespace Thsis.Unit117

/-- Unit 117: PutnamBench.putnam_1978_a2 (Putnam 1978 A2). Prove exactly this statement; do not change it. -/
theorem proof (n : ℕ)
(npos : n > 0)
(a b : ℝ)
(hab : a ≠ b)
(c : Fin n → ℝ)
(A : Matrix (Fin n) (Fin n) ℝ)
(hA : A = fun i j ↦ ite (i < j) a (ite (i > j) b (c i)))
(p : ℝ → ℝ)
(hp : p = fun x ↦ ∏ i : Fin n, (c i - x))
: (A.det = ((b * p a - a * p b) / (b - a))) := by
  let r : Fin n → ℝ := fun _ => 1
  let J : Matrix (Fin n) (Fin n) ℝ := fun _ _ => 1
  have h_det_affine : ∀ (M : Matrix (Fin n) (Fin n) ℝ),
      ∃ c₀ c₁ : ℝ, ∀ x : ℝ, (M + x • J).det = c₀ + c₁ * x := by
    intro M
    let F : ℕ → ℝ → Matrix (Fin n) (Fin n) ℝ := fun k x i =>
      if (i : ℕ) < k then M i + x • r else M i
    have h_const : ∀ (k : ℕ) (hk : k < n) (x : ℝ),
        ((F k x).updateRow ⟨k, hk⟩ r).det =
        (M.updateRow ⟨k, hk⟩ r).det := by
      intro k hk x
      let G : ℕ → Matrix (Fin n) (Fin n) ℝ := fun j i =>
        if i = ⟨k, hk⟩ then r else if (i : ℕ) < k ∧ j ≤ (i : ℕ) then M i + x • r else M i
      have hG0 : G 0 = (F k x).updateRow ⟨k, hk⟩ r := by
        ext i j
        simp only [Matrix.updateRow_apply]
        rcases eq_or_ne i ⟨k, hk⟩ with rfl | hi_ne
        · simp [G]
        · simp [G, F, hi_ne]
      have hGk : G k = M.updateRow ⟨k, hk⟩ r := by
        ext i j
        simp only [Matrix.updateRow_apply]
        rcases eq_or_ne i ⟨k, hk⟩ with rfl | hi_ne
        · simp [G]
        · simp only [G, hi_ne, ↓reduceIte]
          split_ifs with h
          · omega
          · rfl
      have hG_step : ∀ j : ℕ, j < k → (G (j + 1)).det = (G j).det := by
        intro j hjk
        let j' : Fin n := ⟨j, lt_trans hjk hk⟩
        have hj_ne : j' ≠ ⟨k, hk⟩ := by
          intro heq
          have : j = k := congrArg Fin.val heq
          omega
        have h_upd1 : G j = (G (j + 1)).updateRow j' (M j' + x • r) := by
          ext i l
          simp only [Matrix.updateRow_apply]
          rcases eq_or_ne i j' with rfl | hi_ne
          · simp [G, hj_ne, j', hjk]
          · simp only [G, hi_ne, ↓reduceIte]
            split_ifs with h1 h2 h3
            · rfl
            · rfl
            · exfalso; have : (i : ℕ) = j := by omega
              exact hi_ne (Fin.ext this)
            · exfalso; have : (i : ℕ) = j := by omega
              exact hi_ne (Fin.ext this)
            · rfl
        have h_upd2 : G (j + 1) = (G (j + 1)).updateRow j' (M j') := by
          ext i l
          simp only [Matrix.updateRow_apply]
          rcases eq_or_ne i j' with rfl | hi_ne
          · simp [G, hj_ne, j']
          · simp [hi_ne]
        rw [h_upd1, Matrix.det_updateRow_add, Matrix.det_updateRow_smul]
        have h_zero : ((G (j + 1)).updateRow j' r).det = 0 := by
          apply Matrix.det_zero_of_row_eq hj_ne
          ext l
          rw [Matrix.updateRow_apply, Matrix.updateRow_apply]
          simp [G, hj_ne.symm]
        rw [h_zero, mul_zero, add_zero, ← h_upd2]
      have hG_eq : ∀ j ≤ k, (G j).det = (G 0).det := by
        intro j hj
        induction j with
        | zero => rfl
        | succ m ihm =>
          rw [hG_step m (Nat.lt_of_succ_le hj), ihm (Nat.le_of_succ_le hj)]
      rw [← hGk, ← hG0, hG_eq k le_rfl]
    have h_F_aff : ∀ k : ℕ, k ≤ n → ∃ c₀ c₁ : ℝ, ∀ x : ℝ, (F k x).det = c₀ + c₁ * x := by
      intro k hk
      induction k with
      | zero =>
        refine ⟨M.det, 0, fun x => ?_⟩
        have hF0 : F 0 x = M := by ext i j; simp [F]
        rw [hF0, zero_mul, add_zero]
      | succ k ih =>
        obtain ⟨c₀, c₁, hc⟩ := ih (Nat.le_of_succ_le hk)
        have hk_lt : k < n := hk
        let k' : Fin n := ⟨k, hk_lt⟩
        let d : ℝ := (M.updateRow k' r).det
        refine ⟨c₀, c₁ + d, fun x => ?_⟩
        have h_upd : F (k + 1) x = (F k x).updateRow k' (M k' + x • r) := by
          ext i j
          simp only [Matrix.updateRow_apply]
          rcases eq_or_ne i k' with rfl | hi_ne
          · simp [F, k']
          · simp only [F, hi_ne, ↓reduceIte]
            split_ifs with h1 h2
            · rfl
            · exfalso; have : (i : ℕ) = k := by omega
              exact hi_ne (Fin.ext this)
            · exfalso; have : (i : ℕ) = k := by omega
              exact hi_ne (Fin.ext this)
            · rfl
        have h_upd_same : (F k x).updateRow k' (M k') = F k x := by
          ext i j
          simp only [Matrix.updateRow_apply]
          rcases eq_or_ne i k' with rfl | hi_ne
          · simp [F, k']
          · simp [F, hi_ne]
        rw [h_upd, Matrix.det_updateRow_add, Matrix.det_updateRow_smul, h_upd_same, hc x]
        have h_c : ((F k x).updateRow k' r).det = d := h_const k hk_lt x
        rw [h_c]
        ring
    obtain ⟨c₀, c₁, hc⟩ := h_F_aff n le_rfl
    refine ⟨c₀, c₁, fun x => ?_⟩
    have hFn : F n x = M + x • J := by
      ext i j
      change F n x i j = M i j + x * J i j
      simp [F, r, J, i.isLt]
    rw [← hFn, hc x]
  obtain ⟨c₀, c₁, hc⟩ := h_det_affine A
  have h0 : A.det = c₀ := by
    have := hc 0
    simpa using this
  have ha_det : (A + (-a) • J).det = p a := by
    have h_low : (A + (-a) • J).IsLowerTriangular := by
      intro i j hij
      have hij' : i < j := hij
      change A i j + (-a) * J i j = 0
      rw [hA]
      simp [hij', J]
    rw [Matrix.det_of_isLowerTriangular _ h_low, hp]
    refine Finset.prod_congr rfl fun i _ => ?_
    change A i i + (-a) * J i i = c i - a
    simp [J, hA]
    ring
  have hb_det : (A + (-b) • J).det = p b := by
    have h_up : (A + (-b) • J).IsUpperTriangular := by
      intro i j hij
      have hij' : j < i := hij
      change A i j + (-b) * J i j = 0
      rw [hA]
      simp [hij', not_lt_of_gt hij', J]
    rw [Matrix.det_of_isUpperTriangular h_up, hp]
    refine Finset.prod_congr rfl fun i _ => ?_
    change A i i + (-b) * J i i = c i - b
    simp [J, hA]
    ring
  have ha_eq : p a = c₀ + c₁ * (-a) := ha_det ▸ hc (-a)
  have hb_eq : p b = c₀ + c₁ * (-b) := hb_det ▸ hc (-b)
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  rw [eq_div_iff hba]
  linear_combination (b - a) * h0 - b * ha_eq + a * hb_eq

end Thsis.Unit117

