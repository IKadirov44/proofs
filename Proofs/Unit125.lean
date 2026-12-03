import Statements.PutnamBench.Putnam1979A6

open Set
open PutnamBench

namespace Thsis.Unit125

/-- Unit 125: PutnamBench.putnam_1979_a6 (Putnam 1979 A6). Prove exactly this statement; do not change it. -/
theorem proof (n : ℕ)
(p : ℕ → ℝ)
(hp : ∀ i ∈ Finset.range n, p i ∈ Icc 0 1)
: ∃ x ∈ Icc 0 1, (∀ i ∈ Finset.range n, x ≠ p i) ∧ ∑ i ∈ Finset.range n, 1/|x - p i| ≤ 8*n*∑ i ∈ Finset.range n, (1 : ℝ)/(2*i + 1) := by
  by_cases hn : n = 0
  · subst hn
    refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_, ?_⟩
    · intro i hi
      simp at hi
    · simp
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
  have hn_real : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  let x : ℕ → ℝ := fun k => (2 * (k : ℝ) + 1) / (4 * (n : ℝ))
  have hx_mem : ∀ k ∈ Finset.range (2 * n), x k ∈ Icc (0 : ℝ) 1 := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hk_real : (k : ℝ) + 1 ≤ 2 * (n : ℝ) := by exact_mod_cast hk
    constructor
    · dsimp [x]; positivity
    · dsimp [x]
      rw [div_le_one (by positivity)]
      linarith
  let S : Finset ℕ := (Finset.range (2 * n)).filter (fun k => ∀ i ∈ Finset.range n, (1 : ℝ) / (4 * n) ≤ |x k - p i|)
  have hS_card : n ≤ S.card := by
    let T : Finset ℕ := (Finset.range (2 * n)).filter (fun k => ¬ ∀ i ∈ Finset.range n, (1 : ℝ) / (4 * n) ≤ |x k - p i|)
    have hST : S.card + T.card = (Finset.range (2 * n)).card := by
      have h_disj : Disjoint S T := by
        rw [Finset.disjoint_left]
        intro k hkS hkT
        exact (Finset.mem_filter.mp hkT).2 (Finset.mem_filter.mp hkS).2
      rw [← Finset.card_union_of_disjoint h_disj]
      congr 1
      ext k
      simp only [Finset.mem_union, Finset.mem_filter, S, T]
      tauto
    rw [Finset.card_range] at hST
    let Ti : ℕ → Finset ℕ := fun i => (Finset.range (2 * n)).filter (fun k => |x k - p i| < (1 : ℝ) / (4 * n))
    have hT_sub : T ⊆ (Finset.range n).biUnion Ti := by
      intro k hk
      rw [Finset.mem_filter] at hk
      push Not at hk
      rcases hk with ⟨hk_range, i, hi_range, hi_lt⟩
      rw [Finset.mem_biUnion]
      exact ⟨i, hi_range, Finset.mem_filter.mpr ⟨hk_range, hi_lt⟩⟩
    have hTi_card : ∀ i, (Ti i).card ≤ 1 := by
      intro i
      rw [Finset.card_le_one]
      intro k₁ hk₁ k₂ hk₂
      rw [Finset.mem_filter] at hk₁ hk₂
      by_contra hne
      have hdiff_ge : (1 : ℝ) / (2 * n) ≤ |x k₁ - x k₂| := by
        have h_eq : x k₁ - x k₂ = ((k₁ : ℝ) - k₂) / (2 * n) := by
          dsimp [x]; field_simp; ring
        rw [h_eq, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * n)]
        rw [div_le_div_iff_of_pos_right (by positivity)]
        have h_abs : (1 : ℝ) ≤ |(k₁ : ℝ) - k₂| := by
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have h1 : (k₁ : ℝ) + 1 ≤ k₂ := by exact_mod_cast hlt
            rw [abs_of_neg (by linarith)]
            linarith
          · have h1 : (k₂ : ℝ) + 1 ≤ k₁ := by exact_mod_cast hgt
            rw [abs_of_pos (by linarith)]
            linarith
        exact h_abs
      have hdiff_lt : |x k₁ - x k₂| < (1 : ℝ) / (2 * n) := by
        have htri : |x k₁ - x k₂| ≤ |x k₁ - p i| + |x k₂ - p i| := by
          calc |x k₁ - x k₂| = |(x k₁ - p i) - (x k₂ - p i)| := by ring_nf
            _ ≤ |x k₁ - p i| + |x k₂ - p i| := abs_sub _ _
        have hsum_lt : |x k₁ - p i| + |x k₂ - p i| < (1 : ℝ) / (4 * n) + (1 : ℝ) / (4 * n) :=
          add_lt_add hk₁.2 hk₂.2
        have h_eq : (1 : ℝ) / (4 * n) + (1 : ℝ) / (4 * n) = (1 : ℝ) / (2 * n) := by ring
        linarith
      linarith
    have hT_le : T.card ≤ n := by
      calc T.card ≤ ((Finset.range n).biUnion Ti).card := Finset.card_le_card hT_sub
        _ ≤ ∑ i ∈ Finset.range n, (Ti i).card := Finset.card_biUnion_le
        _ ≤ ∑ _i ∈ Finset.range n, 1 := Finset.sum_le_sum (fun i _ => hTi_card i)
        _ = n := by simp
    omega
  have hS_nonempty : S.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le hn_pos hS_card)
  have h_half_bound : ∀ L R : ℕ, L + R ≤ 2 * n →
      ∑ r ∈ Finset.range L, (1 : ℝ) / (2 * r + 1) + ∑ r ∈ Finset.range R, (1 : ℝ) / (2 * r + 1) ≤
        2 * ∑ r ∈ Finset.range n, (1 : ℝ) / (2 * r + 1) := by
    have h_wlog : ∀ L R : ℕ, R ≤ L → L + R ≤ 2 * n →
        ∑ r ∈ Finset.range L, (1 : ℝ) / (2 * r + 1) + ∑ r ∈ Finset.range R, (1 : ℝ) / (2 * r + 1) ≤
          2 * ∑ r ∈ Finset.range n, (1 : ℝ) / (2 * r + 1) := by
      intro L R hRL hLR
      by_cases hLn : L ≤ n
      · have hRn : R ≤ n := le_trans hRL hLn
        have h1 : ∑ r ∈ Finset.range L, (1 : ℝ) / (2 * r + 1) ≤ ∑ r ∈ Finset.range n, (1 : ℝ) / (2 * r + 1) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hLn) (fun _ _ _ => by positivity)
        have h2 : ∑ r ∈ Finset.range R, (1 : ℝ) / (2 * r + 1) ≤ ∑ r ∈ Finset.range n, (1 : ℝ) / (2 * r + 1) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hRn) (fun _ _ _ => by positivity)
        linarith
      · have hnL : n < L := lt_of_not_ge hLn
        have hRn : R ≤ n := by omega
        have hsplitL : ∑ r ∈ Finset.range L, (1 : ℝ) / (2 * r + 1) =
            ∑ r ∈ Finset.range n, (1 : ℝ) / (2 * r + 1) + ∑ r ∈ Finset.Ico n L, (1 : ℝ) / (2 * r + 1) := by
          simp only [Finset.range_eq_Ico]
          exact (Finset.sum_Ico_consecutive _ (Nat.zero_le n) hnL.le).symm
        have hsplitn : ∑ r ∈ Finset.range n, (1 : ℝ) / (2 * r + 1) =
            ∑ r ∈ Finset.range R, (1 : ℝ) / (2 * r + 1) + ∑ r ∈ Finset.Ico R n, (1 : ℝ) / (2 * r + 1) := by
          simp only [Finset.range_eq_Ico]
          exact (Finset.sum_Ico_consecutive _ (Nat.zero_le R) hRn).symm
        have h_ico_L : ∑ r ∈ Finset.Ico n L, (1 : ℝ) / (2 * r + 1) ≤ ((L - n : ℕ) : ℝ) * ((1 : ℝ) / (2 * n + 1)) := by
          calc ∑ r ∈ Finset.Ico n L, (1 : ℝ) / (2 * r + 1)
              ≤ ∑ _r ∈ Finset.Ico n L, (1 : ℝ) / (2 * n + 1) := by
                apply Finset.sum_le_sum
                intro r hr
                rw [Finset.mem_Ico] at hr
                gcongr
                exact_mod_cast hr.1
            _ = ((L - n : ℕ) : ℝ) * ((1 : ℝ) / (2 * n + 1)) := by
                rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
        have h_ico_R : ((n - R : ℕ) : ℝ) * ((1 : ℝ) / (2 * n + 1)) ≤ ∑ r ∈ Finset.Ico R n, (1 : ℝ) / (2 * r + 1) := by
          calc ((n - R : ℕ) : ℝ) * ((1 : ℝ) / (2 * n + 1))
              = ∑ _r ∈ Finset.Ico R n, (1 : ℝ) / (2 * n + 1) := by
                rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
            _ ≤ ∑ r ∈ Finset.Ico R n, (1 : ℝ) / (2 * r + 1) := by
                apply Finset.sum_le_sum
                intro r hr
                rw [Finset.mem_Ico] at hr
                gcongr
                exact_mod_cast hr.2.le
        have h_len : ((L - n : ℕ) : ℝ) ≤ ((n - R : ℕ) : ℝ) := by
          exact_mod_cast (by omega : L - n ≤ n - R)
        have h_mid : ∑ r ∈ Finset.Ico n L, (1 : ℝ) / (2 * r + 1) ≤ ∑ r ∈ Finset.Ico R n, (1 : ℝ) / (2 * r + 1) := by
          calc ∑ r ∈ Finset.Ico n L, (1 : ℝ) / (2 * r + 1)
              ≤ ((L - n : ℕ) : ℝ) * ((1 : ℝ) / (2 * n + 1)) := h_ico_L
            _ ≤ ((n - R : ℕ) : ℝ) * ((1 : ℝ) / (2 * n + 1)) := by gcongr
            _ ≤ ∑ r ∈ Finset.Ico R n, (1 : ℝ) / (2 * r + 1) := h_ico_R
        linarith
    intro L R hLR
    rcases le_total R L with hRL | hLR'
    · exact h_wlog L R hRL hLR
    · rw [add_comm]
      exact h_wlog R L hLR' (by omega)
  have h_sum_i : ∀ i ∈ Finset.range n,
      ∑ k ∈ S, 1 / |x k - p i| ≤ 8 * n * ∑ r ∈ Finset.range n, (1 : ℝ) / (2 * r + 1) := by
    intro i _
    let S_L := S.filter (fun k => x k < p i)
    let S_R := S.filter (fun k => p i < x k)
    have hS_part : S = S_L ∪ S_R := by
      ext k
      simp only [Finset.mem_union, Finset.mem_filter, S_L, S_R]
      constructor
      · intro hk
        have hne : x k ≠ p i := by
          intro heq
          have hge := (Finset.mem_filter.mp hk).2 i (by assumption)
          rw [heq, sub_self, abs_zero] at hge
          have : (0 : ℝ) < 1 / (4 * n) := by positivity
          linarith
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inl ⟨hk, hlt⟩
        · exact Or.inr ⟨hk, hgt⟩
      · rintro (⟨hk, _⟩ | ⟨hk, _⟩) <;> exact hk
    have hS_disj : Disjoint S_L S_R := by
      rw [Finset.disjoint_left]
      intro k hkL hkR
      rw [Finset.mem_filter] at hkL hkR
      linarith
    have hS_sum_split : ∑ k ∈ S, 1 / |x k - p i| =
        ∑ k ∈ S_L, 1 / |x k - p i| + ∑ k ∈ S_R, 1 / |x k - p i| := by
      rw [hS_part, Finset.sum_union hS_disj]
    have h_card_sum : S_L.card + S_R.card ≤ 2 * n := by
      rw [← Finset.card_union_of_disjoint hS_disj, ← hS_part]
      exact (Finset.card_filter_le _ _).trans (by rw [Finset.card_range])
    have h_bound_R : ∑ k ∈ S_R, 1 / |x k - p i| ≤
        (4 * n : ℝ) * ∑ r ∈ Finset.range S_R.card, (1 : ℝ) / (2 * r + 1) := by
      by_cases hR : S_R.Nonempty
      · let k₀ := S_R.min' hR
        have hk₀_mem : k₀ ∈ S_R := Finset.min'_mem S_R hR
        have hk₀_S : k₀ ∈ S := (Finset.mem_filter.mp hk₀_mem).1
        have hk₀_gt : p i < x k₀ := (Finset.mem_filter.mp hk₀_mem).2
        have hk₀_dist : (1 : ℝ) / (4 * n) ≤ x k₀ - p i := by
          have h := (Finset.mem_filter.mp hk₀_S).2 i (by assumption)
          rwa [abs_of_pos (sub_pos.mpr hk₀_gt)] at h
        let rankR : ℕ → ℕ := fun k => (S_R.filter (· < k)).card
        have h_term : ∀ k ∈ S_R, 1 / |x k - p i| ≤ (4 * n : ℝ) / (2 * (rankR k : ℝ) + 1) := by
          intro k hk
          have hk_gt : p i < x k := (Finset.mem_filter.mp hk).2
          have hk₀_le : k₀ ≤ k := Finset.min'_le S_R k hk
          have h_sub : S_R.filter (· < k) ⊆ Finset.Ico k₀ k := by
            intro m hm
            rw [Finset.mem_filter] at hm
            rw [Finset.mem_Ico]
            exact ⟨Finset.min'_le S_R m hm.1, hm.2⟩
          have h_rank_le : rankR k ≤ k - k₀ := by
            calc rankR k = (S_R.filter (· < k)).card := rfl
              _ ≤ (Finset.Ico k₀ k).card := Finset.card_le_card h_sub
              _ = k - k₀ := Nat.card_Ico k₀ k
          have h_dist : (2 * (rankR k : ℝ) + 1) / (4 * n) ≤ |x k - p i| := by
            rw [abs_of_pos (sub_pos.mpr hk_gt)]
            have h_xdiff : (rankR k : ℝ) / (2 * n) ≤ x k - x k₀ := by
              have h_eq : x k - x k₀ = ((k : ℝ) - k₀) / (2 * n) := by
                dsimp [x]; field_simp; ring
              rw [h_eq]
              gcongr
              have h1 : (rankR k : ℝ) + k₀ ≤ k := by exact_mod_cast (by omega : rankR k + k₀ ≤ k)
              linarith
            have h_sum_eq : (2 * (rankR k : ℝ) + 1) / (4 * n) = (rankR k : ℝ) / (2 * n) + 1 / (4 * n) := by ring
            linarith
          rw [div_le_div_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hk_gt.ne')) (by linarith [Nat.cast_nonneg (α := ℝ) (rankR k)])]
          calc 1 * (2 * (rankR k : ℝ) + 1) = (2 * (rankR k : ℝ) + 1) / (4 * n) * (4 * n) := by
                rw [div_mul_cancel₀ _ (by positivity), one_mul]
            _ ≤ |x k - p i| * (4 * n) := by gcongr
            _ = (4 * n : ℝ) * |x k - p i| := by ring
        have h_bij : ∀ k ∈ S_R, rankR k ∈ Finset.range S_R.card := by
          intro k hk
          rw [Finset.mem_range]
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
          exact ⟨k, hk, fun hm => by rw [Finset.mem_filter] at hm; exact lt_irrefl k hm.2⟩
        have h_inj : ∀ k₁ ∈ S_R, ∀ k₂ ∈ S_R, rankR k₁ = rankR k₂ → k₁ = k₂ := by
          intro k₁ hk₁ k₂ hk₂ heq
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hsub : S_R.filter (· < k₁) ⊂ S_R.filter (· < k₂) := by
              rw [Finset.ssubset_iff_of_subset]
              · exact ⟨k₁, Finset.mem_filter.mpr ⟨hk₁, hlt⟩, fun hm => by
                  rw [Finset.mem_filter] at hm; exact lt_irrefl k₁ hm.2⟩
              · intro m hm
                rw [Finset.mem_filter] at hm ⊢
                exact ⟨hm.1, lt_trans hm.2 hlt⟩
            exact (Finset.card_lt_card hsub).ne heq
          · have hsub : S_R.filter (· < k₂) ⊂ S_R.filter (· < k₁) := by
              rw [Finset.ssubset_iff_of_subset]
              · exact ⟨k₂, Finset.mem_filter.mpr ⟨hk₂, hgt⟩, fun hm => by
                  rw [Finset.mem_filter] at hm; exact lt_irrefl k₂ hm.2⟩
              · intro m hm
                rw [Finset.mem_filter] at hm ⊢
                exact ⟨hm.1, lt_trans hm.2 hgt⟩
            exact (Finset.card_lt_card hsub).ne heq.symm
        calc ∑ k ∈ S_R, 1 / |x k - p i|
            ≤ ∑ k ∈ S_R, (4 * n : ℝ) / (2 * (rankR k : ℝ) + 1) := Finset.sum_le_sum h_term
          _ = ∑ r ∈ S_R.image rankR, (4 * n : ℝ) / (2 * (r : ℝ) + 1) := by
              rw [Finset.sum_image]
              intro k₁ hk₁ k₂ hk₂ heq
              exact h_inj k₁ hk₁ k₂ hk₂ heq
          _ ≤ ∑ r ∈ Finset.range S_R.card, (4 * n : ℝ) / (2 * (r : ℝ) + 1) := by
              apply Finset.sum_le_sum_of_subset_of_nonneg
              · intro r hr
                rcases Finset.mem_image.mp hr with ⟨k, hk, rfl⟩
                exact h_bij k hk
              · intro _ _ _; positivity
          _ = (4 * n : ℝ) * ∑ r ∈ Finset.range S_R.card, (1 : ℝ) / (2 * r + 1) := by
              rw [Finset.mul_sum]
              congr 1; ext r; ring
      · have hR' : S_R = ∅ := Finset.not_nonempty_iff_eq_empty.mp hR
        rw [hR']
        simp
    have h_bound_L : ∑ k ∈ S_L, 1 / |x k - p i| ≤
        (4 * n : ℝ) * ∑ r ∈ Finset.range S_L.card, (1 : ℝ) / (2 * r + 1) := by
      by_cases hL : S_L.Nonempty
      · let k₁ := S_L.max' hL
        have hk₁_mem : k₁ ∈ S_L := Finset.max'_mem S_L hL
        have hk₁_S : k₁ ∈ S := (Finset.mem_filter.mp hk₁_mem).1
        have hk₁_lt : x k₁ < p i := (Finset.mem_filter.mp hk₁_mem).2
        have hk₁_dist : (1 : ℝ) / (4 * n) ≤ p i - x k₁ := by
          have h := (Finset.mem_filter.mp hk₁_S).2 i (by assumption)
          rwa [abs_of_neg (sub_neg.mpr hk₁_lt), neg_sub] at h
        let rankL : ℕ → ℕ := fun k => (S_L.filter (k < ·)).card
        have h_term : ∀ k ∈ S_L, 1 / |x k - p i| ≤ (4 * n : ℝ) / (2 * (rankL k : ℝ) + 1) := by
          intro k hk
          have hk_lt : x k < p i := (Finset.mem_filter.mp hk).2
          have hk_le_k₁ : k ≤ k₁ := Finset.le_max' S_L k hk
          have h_sub : S_L.filter (k < ·) ⊆ Finset.Ioc k k₁ := by
            intro m hm
            rw [Finset.mem_filter] at hm
            rw [Finset.mem_Ioc]
            exact ⟨hm.2, Finset.le_max' S_L m hm.1⟩
          have h_rank_le : rankL k ≤ k₁ - k := by
            calc rankL k = (S_L.filter (k < ·)).card := rfl
              _ ≤ (Finset.Ioc k k₁).card := Finset.card_le_card h_sub
              _ = k₁ - k := Nat.card_Ioc k k₁
          have h_dist : (2 * (rankL k : ℝ) + 1) / (4 * n) ≤ |x k - p i| := by
            rw [abs_of_neg (sub_neg.mpr hk_lt), neg_sub]
            have h_xdiff : (rankL k : ℝ) / (2 * n) ≤ x k₁ - x k := by
              have h_eq : x k₁ - x k = ((k₁ : ℝ) - k) / (2 * n) := by
                dsimp [x]; field_simp; ring
              rw [h_eq]
              gcongr
              have h1 : (rankL k : ℝ) + k ≤ k₁ := by exact_mod_cast (by omega : rankL k + k ≤ k₁)
              linarith
            have h_sum_eq : (2 * (rankL k : ℝ) + 1) / (4 * n) = (rankL k : ℝ) / (2 * n) + 1 / (4 * n) := by ring
            linarith
          rw [div_le_div_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hk_lt.ne)) (by linarith [Nat.cast_nonneg (α := ℝ) (rankL k)])]
          calc 1 * (2 * (rankL k : ℝ) + 1) = (2 * (rankL k : ℝ) + 1) / (4 * n) * (4 * n) := by
                rw [div_mul_cancel₀ _ (by positivity), one_mul]
            _ ≤ |x k - p i| * (4 * n) := by gcongr
            _ = (4 * n : ℝ) * |x k - p i| := by ring
        have h_bij : ∀ k ∈ S_L, rankL k ∈ Finset.range S_L.card := by
          intro k hk
          rw [Finset.mem_range]
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
          exact ⟨k, hk, fun hm => by rw [Finset.mem_filter] at hm; exact lt_irrefl k hm.2⟩
        have h_inj : ∀ k₁' ∈ S_L, ∀ k₂' ∈ S_L, rankL k₁' = rankL k₂' → k₁' = k₂' := by
          intro k₁' hk₁' k₂' hk₂' heq
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hsub : S_L.filter (k₂' < ·) ⊂ S_L.filter (k₁' < ·) := by
              rw [Finset.ssubset_iff_of_subset]
              · exact ⟨k₂', Finset.mem_filter.mpr ⟨hk₂', hlt⟩, fun hm => by
                  rw [Finset.mem_filter] at hm; exact lt_irrefl k₂' hm.2⟩
              · intro m hm
                rw [Finset.mem_filter] at hm ⊢
                exact ⟨hm.1, lt_trans hlt hm.2⟩
            exact (Finset.card_lt_card hsub).ne heq.symm
          · have hsub : S_L.filter (k₁' < ·) ⊂ S_L.filter (k₂' < ·) := by
              rw [Finset.ssubset_iff_of_subset]
              · exact ⟨k₁', Finset.mem_filter.mpr ⟨hk₁', hgt⟩, fun hm => by
                  rw [Finset.mem_filter] at hm; exact lt_irrefl k₁' hm.2⟩
              · intro m hm
                rw [Finset.mem_filter] at hm ⊢
                exact ⟨hm.1, lt_trans hgt hm.2⟩
            exact (Finset.card_lt_card hsub).ne heq
        calc ∑ k ∈ S_L, 1 / |x k - p i|
            ≤ ∑ k ∈ S_L, (4 * n : ℝ) / (2 * (rankL k : ℝ) + 1) := Finset.sum_le_sum h_term
          _ = ∑ r ∈ S_L.image rankL, (4 * n : ℝ) / (2 * (r : ℝ) + 1) := by
              rw [Finset.sum_image]
              intro k₁' hk₁' k₂' hk₂' heq
              exact h_inj k₁' hk₁' k₂' hk₂' heq
          _ ≤ ∑ r ∈ Finset.range S_L.card, (4 * n : ℝ) / (2 * (r : ℝ) + 1) := by
              apply Finset.sum_le_sum_of_subset_of_nonneg
              · intro r hr
                rcases Finset.mem_image.mp hr with ⟨k, hk, rfl⟩
                exact h_bij k hk
              · intro _ _ _; positivity
          _ = (4 * n : ℝ) * ∑ r ∈ Finset.range S_L.card, (1 : ℝ) / (2 * r + 1) := by
              rw [Finset.mul_sum]
              congr 1; ext r; ring
      · have hL' : S_L = ∅ := Finset.not_nonempty_iff_eq_empty.mp hL
        rw [hL']
        simp
    calc ∑ k ∈ S, 1 / |x k - p i|
        = ∑ k ∈ S_L, 1 / |x k - p i| + ∑ k ∈ S_R, 1 / |x k - p i| := hS_sum_split
      _ ≤ (4 * n : ℝ) * ∑ r ∈ Finset.range S_L.card, (1 : ℝ) / (2 * r + 1) +
            (4 * n : ℝ) * ∑ r ∈ Finset.range S_R.card, (1 : ℝ) / (2 * r + 1) := add_le_add h_bound_L h_bound_R
      _ = (4 * n : ℝ) * (∑ r ∈ Finset.range S_L.card, (1 : ℝ) / (2 * r + 1) +
            ∑ r ∈ Finset.range S_R.card, (1 : ℝ) / (2 * r + 1)) := by ring
      _ ≤ (4 * n : ℝ) * (2 * ∑ r ∈ Finset.range n, (1 : ℝ) / (2 * r + 1)) := by
          gcongr
          exact h_half_bound S_L.card S_R.card h_card_sum
      _ = 8 * n * ∑ r ∈ Finset.range n, (1 : ℝ) / (2 * r + 1) := by ring
  let f : ℕ → ℝ := fun k => ∑ i ∈ Finset.range n, 1 / |x k - p i|
  have h_double_sum : ∑ k ∈ S, f k ≤ (n : ℝ) * (8 * n * ∑ r ∈ Finset.range n, (1 : ℝ) / (2 * r + 1)) := by
    calc ∑ k ∈ S, f k
        = ∑ i ∈ Finset.range n, ∑ k ∈ S, 1 / |x k - p i| := Finset.sum_comm
      _ ≤ ∑ _i ∈ Finset.range n, (8 * n * ∑ r ∈ Finset.range n, (1 : ℝ) / (2 * r + 1)) := Finset.sum_le_sum h_sum_i
      _ = (n : ℝ) * (8 * n * ∑ r ∈ Finset.range n, (1 : ℝ) / (2 * r + 1)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rcases Finset.exists_min_image S f hS_nonempty with ⟨k, hk_S, hk_min⟩
  have hk_range : k ∈ Finset.range (2 * n) := (Finset.mem_filter.mp hk_S).1
  refine ⟨x k, hx_mem k hk_range, ?_, ?_⟩
  · intro i hi
    have hge := (Finset.mem_filter.mp hk_S).2 i hi
    intro heq
    rw [heq, sub_self, abs_zero] at hge
    have : (0 : ℝ) < 1 / (4 * n) := by positivity
    linarith
  · have hf_nonneg : 0 ≤ f k := Finset.sum_nonneg (fun _ _ => by positivity)
    have h_card_real : (n : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hS_card
    have h1 : (n : ℝ) * f k ≤ (S.card : ℝ) * f k := mul_le_mul_of_nonneg_right h_card_real hf_nonneg
    have h2 : (S.card : ℝ) * f k ≤ ∑ k' ∈ S, f k' := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum (fun k' hk' => hk_min k' hk')
    have h3 : (n : ℝ) * f k ≤ (n : ℝ) * (8 * n * ∑ r ∈ Finset.range n, (1 : ℝ) / (2 * r + 1)) :=
      h1.trans (h2.trans h_double_sum)
    exact le_of_mul_le_mul_left h3 hn_real

end Thsis.Unit125
