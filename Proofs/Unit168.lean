import Statements.PutnamBench.Putnam1993A4

open PutnamBench

namespace Thsis.Unit168

private lemma prefix_sum_succ {n : ℕ} (f : Fin n → ℤ) {k : ℕ} (hk : k < n) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < k + 1), f i) =
    (∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < k), f i) + f ⟨k, hk⟩ := by
  have h_eq : Finset.univ.filter (fun i : Fin n => (i : ℕ) < k + 1) =
      insert ⟨k, hk⟩ (Finset.univ.filter (fun i : Fin n => (i : ℕ) < k)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have h_not : (⟨k, hk⟩ : Fin n) ∉ Finset.univ.filter (fun i : Fin n => (i : ℕ) < k) := by
    simp
  rw [h_eq, Finset.sum_insert h_not, add_comm]

private lemma prefix_sum_diff {n : ℕ} (f : Fin n → ℤ) {k₁ k₂ : ℕ} (h12 : k₁ ≤ k₂) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < k₂), f i) -
    (∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < k₁), f i) =
    ∑ i ∈ Finset.univ.filter (fun i : Fin n => k₁ ≤ (i : ℕ) ∧ (i : ℕ) < k₂), f i := by
  have h_part : Finset.univ.filter (fun i : Fin n => (i : ℕ) < k₂) =
      Finset.univ.filter (fun i : Fin n => (i : ℕ) < k₁) ∪
      Finset.univ.filter (fun i : Fin n => k₁ ≤ (i : ℕ) ∧ (i : ℕ) < k₂) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    omega
  have h_disj : Disjoint
      (Finset.univ.filter (fun i : Fin n => (i : ℕ) < k₁))
      (Finset.univ.filter (fun i : Fin n => k₁ ≤ (i : ℕ) ∧ (i : ℕ) < k₂)) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
    omega
  rw [h_part, Finset.sum_union h_disj]
  ring

private lemma prefix_sum_mono {n : ℕ} {f : Fin n → ℤ} (hf : ∀ i, 0 < f i)
    {k₁ k₂ : ℕ} (h12 : k₁ ≤ k₂) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < k₁), f i) ≤
    (∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < k₂), f i) := by
  have hdiff := prefix_sum_diff f h12
  have hnonneg : 0 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n => k₁ ≤ (i : ℕ) ∧ (i : ℕ) < k₂), f i :=
    Finset.sum_nonneg fun i _ => le_of_lt (hf i)
  linarith

private lemma prefix_sum_strictMono {n : ℕ} {f : Fin n → ℤ} (hf : ∀ i, 0 < f i)
    {k₁ k₂ : ℕ} (h12 : k₁ < k₂) (hk2 : k₂ ≤ n) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < k₁), f i) <
    (∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < k₂), f i) := by
  have hdiff := prefix_sum_diff f (le_of_lt h12)
  have h_mem : (⟨k₁, by omega⟩ : Fin n) ∈
      Finset.univ.filter (fun i : Fin n => k₁ ≤ (i : ℕ) ∧ (i : ℕ) < k₂) := by
    simp [h12]
  have h_pos : 0 < ∑ i ∈ Finset.univ.filter (fun i : Fin n => k₁ ≤ (i : ℕ) ∧ (i : ℕ) < k₂), f i := by
    refine Finset.sum_pos' (fun i _ => le_of_lt (hf i)) ⟨⟨k₁, by omega⟩, h_mem, hf _⟩
  linarith

private lemma pigeonhole_sums {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (x : Fin a → ℤ) (y : Fin b → ℤ)
    (hx : ∀ i, 0 < x i) (hy : ∀ j, 0 < y j ∧ y j ≤ a)
    (hle : ∑ i, x i ≤ ∑ j, y j) :
    ∃ (is : Finset (Fin a)) (js : Finset (Fin b)),
      is ≠ ∅ ∧ (∑ i ∈ is, x i) = (∑ j ∈ js, y j) := by
  let X : ℕ → ℤ := fun k => ∑ i ∈ Finset.univ.filter (fun i : Fin a => (i : ℕ) < k), x i
  let Y : ℕ → ℤ := fun m => ∑ j ∈ Finset.univ.filter (fun j : Fin b => (j : ℕ) < m), y j
  have hX0 : X 0 = 0 := by simp [X]
  have hY0 : Y 0 = 0 := by simp [Y]
  have hXa : X a = ∑ i, x i := by simp [X]
  have hYb : Y b = ∑ j, y j := by simp [Y]
  have h_choose_m : ∀ k : Fin a, ∃ m ≤ b, Y m ≤ X (k.1 + 1) ∧
      (Y m = X (k.1 + 1) ∨ (m < b ∧ X (k.1 + 1) < Y (m + 1))) := by
    intro k
    let S_k : Finset ℕ := (Finset.range (b + 1)).filter (fun m => Y m ≤ X (k.1 + 1))
    have h0_mem : 0 ∈ S_k := by
      simp only [S_k, Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ?_⟩
      rw [hY0]
      have := prefix_sum_strictMono hx (by omega : 0 < k.1 + 1) (by omega)
      change X 0 < X (k.1 + 1) at this
      linarith [hX0]
    let m := S_k.max' ⟨0, h0_mem⟩
    have hm_mem : m ∈ S_k := Finset.max'_mem S_k ⟨0, h0_mem⟩
    simp only [S_k, Finset.mem_filter, Finset.mem_range] at hm_mem
    refine ⟨m, by omega, hm_mem.2, ?_⟩
    rcases eq_or_lt_of_le hm_mem.2 with heq | hlt
    · left; exact heq
    · right
      have hm_lt : m < b := by
        by_contra hnb
        have hmb : m = b := by omega
        rw [hmb, hYb] at hlt
        have hXk_le : X (k.1 + 1) ≤ X a := prefix_sum_mono hx (by omega)
        linarith [hXa, hle]
      refine ⟨hm_lt, ?_⟩
      by_contra h_le
      push Not at h_le
      have h_mem1 : m + 1 ∈ S_k := by
        simp only [S_k, Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, h_le⟩
      have h_le_max : m + 1 ≤ m := Finset.le_max' S_k (m + 1) h_mem1
      omega
  choose m_fn hm_le hm_Yle hm_dich using h_choose_m
  by_cases h_exact : ∃ k : Fin a, Y (m_fn k) = X (k.1 + 1)
  · rcases h_exact with ⟨k, hk⟩
    refine ⟨Finset.univ.filter (fun i : Fin a => (i : ℕ) < k.1 + 1),
            Finset.univ.filter (fun j : Fin b => (j : ℕ) < m_fn k), ?_, hk.symm⟩
    intro h_emp
    have hmem : (⟨0, ha⟩ : Fin a) ∈ Finset.univ.filter (fun i : Fin a => (i : ℕ) < k.1 + 1) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [h_emp] at hmem
    exact Finset.notMem_empty _ hmem
  · push Not at h_exact
    have h_bounds : ∀ k : Fin a, 1 ≤ X (k.1 + 1) - Y (m_fn k) ∧ X (k.1 + 1) - Y (m_fn k) ≤ (a : ℤ) - 1 := by
      intro k
      have h1 : Y (m_fn k) < X (k.1 + 1) := lt_of_le_of_ne (hm_Yle k) (h_exact k)
      rcases hm_dich k with heq | ⟨hm_lt, hlt_succ⟩
      · exact absurd heq (h_exact k)
      · have h_succ : Y (m_fn k + 1) = Y (m_fn k) + y ⟨m_fn k, hm_lt⟩ :=
          prefix_sum_succ y hm_lt
        have hy_le := (hy ⟨m_fn k, hm_lt⟩).2
        omega
    let f : Fin a → Fin (a - 1) := fun k =>
      ⟨(X (k.1 + 1) - Y (m_fn k) - 1).toNat, by
        have hb := h_bounds k
        omega⟩
    have hcard : Fintype.card (Fin (a - 1)) < Fintype.card (Fin a) := by
      simp only [Fintype.card_fin]
      omega
    obtain ⟨k₁, k₂, hne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
    have h_diff_eq : X (k₁.1 + 1) - Y (m_fn k₁) = X (k₂.1 + 1) - Y (m_fn k₂) := by
      have hval := congr_arg Fin.val hfeq
      dsimp [f] at hval
      have hb1 := h_bounds k₁
      have hb2 := h_bounds k₂
      omega
    wlog hlt : k₁.1 < k₂.1 generalizing k₁ k₂
    · exact this k₂ k₁ hne.symm hfeq.symm h_diff_eq.symm (by omega)
    have hX_lt : X (k₁.1 + 1) < X (k₂.1 + 1) :=
      prefix_sum_strictMono hx (by omega) (by omega)
    have hY_lt : Y (m_fn k₁) < Y (m_fn k₂) := by omega
    have hm_lt : m_fn k₁ < m_fn k₂ := by
      by_contra h_ge
      have h_le : m_fn k₂ ≤ m_fn k₁ := by omega
      have := prefix_sum_mono (fun j => (hy j).1) h_le
      change Y (m_fn k₂) ≤ Y (m_fn k₁) at this
      omega
    refine ⟨Finset.univ.filter (fun i : Fin a => k₁.1 + 1 ≤ (i : ℕ) ∧ (i : ℕ) < k₂.1 + 1),
            Finset.univ.filter (fun j : Fin b => m_fn k₁ ≤ (j : ℕ) ∧ (j : ℕ) < m_fn k₂),
            ?_, ?_⟩
    · intro h_emp
      have hmem : (⟨k₁.1 + 1, by omega⟩ : Fin a) ∈
          Finset.univ.filter (fun i : Fin a => k₁.1 + 1 ≤ (i : ℕ) ∧ (i : ℕ) < k₂.1 + 1) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rw [h_emp] at hmem
      exact Finset.notMem_empty _ hmem
    · rw [← prefix_sum_diff x (by omega : k₁.1 + 1 ≤ k₂.1 + 1),
          ← prefix_sum_diff y (le_of_lt hm_lt)]
      change X (k₂.1 + 1) - X (k₁.1 + 1) = Y (m_fn k₂) - Y (m_fn k₁)
      omega

/-- Unit 168: PutnamBench.putnam_1993_a4 (Putnam 1993 A4). Prove exactly this statement; do not change it. -/
theorem proof (x : Fin 19 → ℤ)
  (y : Fin 93 → ℤ)
  (hx : ∀ i, 0 < x i ∧ x i ≤ 93)
  (hy : ∀ j, 0 < y j ∧ y j ≤ 19) :
  ∃ (is : Finset (Fin 19)) (js : Finset (Fin 93)),
    is ≠ ∅ ∧ (∑ i : is, x i) = (∑ j : js, y j) := by
  by_cases hle : ∑ i, x i ≤ ∑ j, y j
  · obtain ⟨is, js, hne, hsum⟩ := pigeonhole_sums (by norm_num) (by norm_num) x y
      (fun i => (hx i).1) hy hle
    refine ⟨is, js, hne, ?_⟩
    simpa [Finset.sum_attach] using hsum
  · push Not at hle
    obtain ⟨js, is, hne, hsum⟩ := pigeonhole_sums (by norm_num) (by norm_num) y x
      (fun j => (hy j).1) hx (le_of_lt hle)
    have h_pos_y : 0 < ∑ j ∈ js, y j := by
      rw [← Finset.nonempty_iff_ne_empty] at hne
      exact Finset.sum_pos' (fun j _ => le_of_lt (hy j).1) ⟨hne.choose, hne.choose_spec, (hy _).1⟩
    have h_pos_x : 0 < ∑ i ∈ is, x i := by linarith
    have his_ne : is ≠ ∅ := by
      intro h
      rw [h, Finset.sum_empty] at h_pos_x
      omega
    refine ⟨is, js, his_ne, ?_⟩
    simpa [Finset.sum_attach] using hsum.symm

end Thsis.Unit168
