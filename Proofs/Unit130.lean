import Statements.PutnamBench.Putnam1980B4

open PutnamBench

namespace Thsis.Unit130

private lemma exists_superset_card_eq {T : Type} [DecidableEq T] {X Y : Finset T}
    (hYX : Y ⊆ X) (hY : Y.card ≤ 10) (hX : 10 ≤ X.card) :
    ∃ Z : Finset T, Y ⊆ Z ∧ Z ⊆ X ∧ Z.card = 10 := by
  have h_ind : ∀ m : ℕ, ∀ Y : Finset T, Y ⊆ X → Y.card + m = 10 →
      ∃ Z : Finset T, Y ⊆ Z ∧ Z ⊆ X ∧ Z.card = 10 := by
    intro m
    induction m with
    | zero =>
      intro Y hYX hcard
      exact ⟨Y, Finset.Subset.rfl, hYX, by omega⟩
    | succ m ih =>
      intro Y hYX hcard
      have h_lt : Y.card < X.card := by omega
      have h_ne : (X \ Y).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have h_sub : X ⊆ Y := Finset.sdiff_eq_empty_iff_subset.mp hemp
        have := Finset.card_le_card h_sub
        omega
      rcases h_ne with ⟨x, hx⟩
      rw [Finset.mem_sdiff] at hx
      have hx_mem : x ∈ X := hx.1
      have hx_not : x ∉ Y := hx.2
      have h_sub' : insert x Y ⊆ X := Finset.insert_subset_iff.mpr ⟨hx_mem, hYX⟩
      have h_card' : (insert x Y).card + m = 10 := by
        rw [Finset.card_insert_of_notMem hx_not]
        omega
      rcases ih (insert x Y) h_sub' h_card' with ⟨Z, hYZ, hZX, hZcard⟩
      exact ⟨Z, Finset.Subset.trans (Finset.subset_insert x Y) hYZ, hZX, hZcard⟩
  exact h_ind (10 - Y.card) Y hYX (by omega)

/-- Unit 130: PutnamBench.putnam_1980_b4 (Putnam 1980 B4). Prove exactly this statement; do not change it. -/
theorem proof {T : Type}
(X : Finset T)
(A : Fin 1066 → Finset T)
(hX : X.card ≥ 10)
(hA : ∀ i : Fin 1066, A i ⊆ X ∧ (A i).card > ((1 : ℚ)/2) * X.card)
: ∃ Y : Finset T, Y ⊆ X ∧ Y.card = 10 ∧ ∀ i : Fin 1066, ∃ y ∈ Y, y ∈ A i := by
  classical
  have hA_nat : ∀ i : Fin 1066, X.card < 2 * (A i).card := by
    intro i
    have hi : ((1 : ℚ) / 2) * (X.card : ℚ) < ((A i).card : ℚ) := (hA i).2
    have hq : (X.card : ℚ) < 2 * ((A i).card : ℚ) := by linarith
    exact_mod_cast hq
  have h_cover : ∀ (k : ℕ) (R : Finset (Fin 1066)), R.card + 1 < 2 ^ (k + 1) →
      ∃ Y : Finset T, Y ⊆ X ∧ Y.card ≤ k ∧ ∀ i ∈ R, ∃ y ∈ Y, y ∈ A i := by
    intro k
    induction k with
    | zero =>
      intro R hR
      have hR0 : R.card = 0 := by
        have : 2 ^ (0 + 1) = 2 := by norm_num
        omega
      rw [Finset.card_eq_zero] at hR0
      subst hR0
      exact ⟨∅, Finset.empty_subset X, by simp, fun i hi => by simp at hi⟩
    | succ k ih =>
      intro R hR
      by_cases hR_empty : R = ∅
      · subst hR_empty
        exact ⟨∅, Finset.empty_subset X, by simp, fun i hi => by simp at hi⟩
      · have hR_ne : R.Nonempty := Finset.nonempty_iff_ne_empty.mpr hR_empty
        have h_sum_gt : ∑ _x ∈ X, R.card < ∑ x ∈ X, 2 * (R.filter (fun i => x ∈ A i)).card := by
          have h_lhs : ∑ _x ∈ X, R.card = X.card * R.card := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
          have h_rhs : ∑ x ∈ X, 2 * (R.filter (fun i => x ∈ A i)).card =
              ∑ i ∈ R, 2 * (A i).card := by
            rw [← Finset.mul_sum, ← Finset.mul_sum]
            congr 1
            have h1 : ∀ x ∈ X, (R.filter (fun i => x ∈ A i)).card =
                ∑ i ∈ R, (if x ∈ A i then 1 else 0) := by
              intro x _
              rw [Finset.card_filter]
            rw [Finset.sum_congr rfl h1, Finset.sum_comm]
            refine Finset.sum_congr rfl (fun i _ => ?_)
            have h_sub : A i ⊆ X := (hA i).1
            rw [← Finset.sum_filter]
            simp only [Finset.sum_const, smul_eq_mul, mul_one]
            congr 1
            ext x
            simp only [Finset.mem_filter]
            exact ⟨fun h => h.2, fun h => ⟨h_sub h, h⟩⟩
          rw [h_lhs, h_rhs]
          calc X.card * R.card = ∑ _i ∈ R, X.card := by
                rw [Finset.sum_const, smul_eq_mul, mul_comm]
            _ < ∑ i ∈ R, 2 * (A i).card := Finset.sum_lt_sum (fun i _ => (hA_nat i).le)
                (by rcases hR_ne with ⟨i₀, hi₀⟩; exact ⟨i₀, hi₀, hA_nat i₀⟩)
        rcases Finset.exists_lt_of_sum_lt h_sum_gt with ⟨y, hyX, hy_lt⟩
        let R' := R.filter (fun i => y ∉ A i)
        have h_part : R'.card + (R.filter (fun i => y ∈ A i)).card = R.card := by
          have h_disj : Disjoint R' (R.filter (fun i => y ∈ A i)) := by
            rw [Finset.disjoint_left]
            intro i hi1 hi2
            exact (Finset.mem_filter.mp hi1).2 (Finset.mem_filter.mp hi2).2
          rw [← Finset.card_union_of_disjoint h_disj]
          congr 1
          ext i
          simp only [Finset.mem_union, Finset.mem_filter, R']
          tauto
        have hR'_lt : R'.card + 1 < 2 ^ (k + 1) := by
          have h_pow : 2 ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := by ring
          omega
        rcases ih R' hR'_lt with ⟨Y', hY'X, hY'card, hY'cov⟩
        refine ⟨insert y Y', Finset.insert_subset_iff.mpr ⟨hyX, hY'X⟩, ?_, ?_⟩
        · exact (Finset.card_insert_le y Y').trans (by omega)
        · intro i hiR
          by_cases hyi : y ∈ A i
          · exact ⟨y, Finset.mem_insert_self y Y', hyi⟩
          · have hiR' : i ∈ R' := Finset.mem_filter.mpr ⟨hiR, hyi⟩
            rcases hY'cov i hiR' with ⟨y', hy'Y', hy'Ai⟩
            exact ⟨y', Finset.mem_insert_of_mem hy'Y', hy'Ai⟩
  have h_univ : (Finset.univ : Finset (Fin 1066)).card + 1 < 2 ^ (10 + 1) := by
    simp only [Finset.card_fin]
    norm_num
  rcases h_cover 10 Finset.univ h_univ with ⟨Y₀, hY₀X, hY₀card, hY₀cov⟩
  rcases exists_superset_card_eq hY₀X hY₀card hX with ⟨Y, hY₀Y, hYX, hYcard⟩
  refine ⟨Y, hYX, hYcard, fun i => ?_⟩
  rcases hY₀cov i (Finset.mem_univ i) with ⟨y, hyY₀, hyAi⟩
  exact ⟨y, hY₀Y hyY₀, hyAi⟩

end Thsis.Unit130
