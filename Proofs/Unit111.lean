import Statements.PutnamBench.Putnam1976B3

open Polynomial Filter Topology ProbabilityTheory MeasureTheory
open PutnamBench

namespace Thsis.Unit111

/-- Unit 111: PutnamBench.putnam_1976_b3 (Putnam 1976 B3). Prove exactly this statement; do not change it. -/
theorem proof (Ω : Type*)
[MeasurableSpace Ω]
(μ : Measure Ω)
[IsProbabilityMeasure μ]
(n : ℕ)
(hn : n ≥ 1)
(a : ℝ)
(ha : 0 ≤ a ∧ a < 1/4)
(u : ℕ → ℝ)
(hu01 : u 0 = 1 ∧ u 1 = 1 - a)
(huk : ∀ k ≥ 1, u (k + 1) = u k - a * (u (k-1)))
(hupos : ∀ k : ℕ, u k > 0)
(events : Fin n → Set Ω)
(heventsmeas : ∀ i : Fin n, MeasurableSet (events i))
(heventsprob : ∀ i : Fin n, μ (events i) ≥ ENNReal.ofReal (1 - a))
(heventsindep : ∀ i : Fin n,
  ProbabilityTheory.Indep (MeasurableSpace.generateFrom {events i})
    (MeasurableSpace.generateFrom (Set.image events {j : Fin n | (j : ℤ) < (i : ℤ) - 1})) μ)
: μ (⋂ i : Fin n, events i) ≥ ENNReal.ofReal (u n) := by
  let A : ℕ → Set Ω := fun k => ⋂ (i : Fin n) (_ : (i : ℕ) < k), events i
  have hA_meas : ∀ k : ℕ, MeasurableSet (A k) := fun k =>
    MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => heventsmeas i
  have hA_0 : A 0 = Set.univ := by
    ext ω; simp [A]
  have hA_n : A n = ⋂ i : Fin n, events i := by
    ext ω; simp [A, Fin.isLt]
  have hA_succ : ∀ k : ℕ, (hk : k < n) → A (k + 1) = A k ∩ events ⟨k, hk⟩ := by
    intro k hk
    ext ω
    simp only [A, Set.mem_iInter, Set.mem_inter_iff]
    constructor
    · intro h
      exact ⟨fun i hi => h i (Nat.lt_succ_of_lt hi), h ⟨k, hk⟩ (Nat.lt_succ_self k)⟩
    · rintro ⟨h1, h2⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
      · exact h1 i hlt
      · have hi_eq : i = ⟨k, hk⟩ := Fin.ext heq
        rw [hi_eq]; exact h2
  have hA_sub : ∀ k : ℕ, 1 ≤ k → A k ⊆ A (k - 1) := by
    intro k hk ω hω
    simp only [A, Set.mem_iInter] at hω ⊢
    intro i hi
    exact hω i (lt_of_lt_of_le hi (Nat.sub_le k 1))
  have h_step : ∀ k : ℕ, 1 ≤ k → k < n →
      μ (A k) ≤ μ (A (k + 1)) + ENNReal.ofReal a * μ (A (k - 1)) := by
    intro k hk1 hkn
    let k' : Fin n := ⟨k, hkn⟩
    have h_part : μ (A k) = μ (A k ∩ events k') + μ (A k ∩ (events k')ᶜ) := by
      have h_disj : Disjoint (A k ∩ events k') (A k ∩ (events k')ᶜ) :=
        disjoint_compl_right.mono inf_le_right inf_le_right
      have h_union : A k ∩ events k' ∪ A k ∩ (events k')ᶜ = A k :=
        Set.inter_union_compl (A k) (events k')
      rw [← measure_union h_disj ((hA_meas k).inter (heventsmeas k').compl), h_union]
    rw [h_part, ← hA_succ k hkn]
    gcongr
    have h_mono : μ (A k ∩ (events k')ᶜ) ≤ μ ((events k')ᶜ ∩ A (k - 1)) := by
      rw [Set.inter_comm (events k')ᶜ]
      exact measure_mono (Set.inter_subset_inter_left _ (hA_sub k hk1))
    refine h_mono.trans ?_
    let m₁ := MeasurableSpace.generateFrom {events k'}
    let m₂ := MeasurableSpace.generateFrom (Set.image events {j : Fin n | (j : ℤ) < (k' : ℤ) - 1})
    have hm1 : MeasurableSet[m₁] (events k')ᶜ :=
      (MeasurableSpace.measurableSet_generateFrom (Set.mem_singleton (events k'))).compl
    have hm2 : MeasurableSet[m₂] (A (k - 1)) := by
      refine MeasurableSet.iInter fun j => MeasurableSet.iInter fun hj => ?_
      apply MeasurableSpace.measurableSet_generateFrom
      refine ⟨j, ?_, rfl⟩
      simp only [Set.mem_setOf_eq, k']
      omega
    have h_indep := (heventsindep k').indepSet_of_measurableSet hm1 hm2
    rw [h_indep.measure_inter_eq_mul]
    apply mul_le_mul_of_nonneg_right _ zero_le
    rw [measure_compl (heventsmeas k') (measure_ne_top μ _), measure_univ]
    have h_one : (1 : ENNReal) = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
    have h_prob := heventsprob k'
    have ha_le1 : a ≤ 1 := by linarith [ha.2]
    have h1a : 0 ≤ 1 - a := by linarith
    calc 1 - μ (events k') ≤ 1 - ENNReal.ofReal (1 - a) := tsub_le_tsub_left h_prob 1
      _ = ENNReal.ofReal 1 - ENNReal.ofReal (1 - a) := by rw [h_one]
      _ = ENNReal.ofReal (1 - (1 - a)) := (ENNReal.ofReal_sub 1 h1a).symm
      _ = ENNReal.ofReal a := by ring_nf
  have h_ind : ∀ k : ℕ, 1 ≤ k → k ≤ n →
      ENNReal.ofReal (u k) ≤ μ (A k) ∧
      μ (A (k - 1)) * ENNReal.ofReal (u k) ≤ μ (A k) * ENNReal.ofReal (u (k - 1)) := by
    intro k hk1 hkn
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0
        simp only [Nat.zero_add, tsub_self]
        rw [hA_0, measure_univ, one_mul, hu01.1, hu01.2, ENNReal.ofReal_one, mul_one]
        have hA1 : A 1 = events ⟨0, hkn⟩ := by
          rw [hA_succ 0 hkn, hA_0, Set.univ_inter]
        rw [hA1]
        exact ⟨heventsprob ⟨0, hkn⟩, heventsprob ⟨0, hkn⟩⟩
      · obtain ⟨ih1, ih2⟩ := ih (by omega) (by omega)
        have hk_lt : k < n := by omega
        have h_st := h_step k (by omega) hk_lt
        have h_mul1 : μ (A k) * ENNReal.ofReal (u k) ≤
            (μ (A (k + 1)) + ENNReal.ofReal a * μ (A (k - 1))) * ENNReal.ofReal (u k) :=
          mul_le_mul_of_nonneg_right h_st zero_le
        rw [add_mul, mul_assoc] at h_mul1
        have h_mul2 : ENNReal.ofReal a * (μ (A (k - 1)) * ENNReal.ofReal (u k)) ≤
            ENNReal.ofReal a * (μ (A k) * ENNReal.ofReal (u (k - 1))) :=
          mul_le_mul_of_nonneg_left ih2 zero_le
        have h_chain : μ (A k) * ENNReal.ofReal (u k) ≤
            μ (A (k + 1)) * ENNReal.ofReal (u k) +
              μ (A k) * (ENNReal.ofReal a * ENNReal.ofReal (u (k - 1))) := by
          calc μ (A k) * ENNReal.ofReal (u k)
              ≤ μ (A (k + 1)) * ENNReal.ofReal (u k) +
                  ENNReal.ofReal a * (μ (A (k - 1)) * ENNReal.ofReal (u k)) := h_mul1
            _ ≤ μ (A (k + 1)) * ENNReal.ofReal (u k) +
                  ENNReal.ofReal a * (μ (A k) * ENNReal.ofReal (u (k - 1))) :=
                add_le_add le_rfl h_mul2
            _ = μ (A (k + 1)) * ENNReal.ofReal (u k) +
                  μ (A k) * (ENNReal.ofReal a * ENNReal.ofReal (u (k - 1))) := by ring
        have hu_eq : u k = u (k + 1) + a * u (k - 1) := by
          linarith [huk k (by omega)]
        have h_ofReal_eq : ENNReal.ofReal (u k) =
            ENNReal.ofReal (u (k + 1)) + ENNReal.ofReal a * ENNReal.ofReal (u (k - 1)) := by
          rw [hu_eq, ENNReal.ofReal_add (hupos (k + 1)).le (mul_nonneg ha.1 (hupos (k - 1)).le),
            ENNReal.ofReal_mul ha.1]
        rw [h_ofReal_eq, mul_add] at h_chain
        have h_fin : μ (A k) * (ENNReal.ofReal a * ENNReal.ofReal (u (k - 1))) ≠ ⊤ :=
          ENNReal.mul_ne_top (measure_ne_top μ _)
            (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
        have h_ratio : μ (A k) * ENNReal.ofReal (u (k + 1)) ≤
            μ (A (k + 1)) * ENNReal.ofReal (u k) := by
          rw [← h_ofReal_eq] at h_chain
          exact (ENNReal.add_le_add_iff_right h_fin).mp h_chain
        have h_lower : ENNReal.ofReal (u (k + 1)) ≤ μ (A (k + 1)) := by
          have h_mul3 : ENNReal.ofReal (u k) * ENNReal.ofReal (u (k + 1)) ≤
              μ (A (k + 1)) * ENNReal.ofReal (u k) := by
            calc ENNReal.ofReal (u k) * ENNReal.ofReal (u (k + 1))
                ≤ μ (A k) * ENNReal.ofReal (u (k + 1)) := mul_le_mul_of_nonneg_right ih1 zero_le
              _ ≤ μ (A (k + 1)) * ENNReal.ofReal (u k) := h_ratio
          rw [mul_comm (ENNReal.ofReal (u k))] at h_mul3
          have huk_pos : 0 < ENNReal.ofReal (u k) := ENNReal.ofReal_pos.mpr (hupos k)
          exact (ENNReal.mul_le_mul_iff_left huk_pos.ne' ENNReal.ofReal_ne_top).mp h_mul3
        exact ⟨h_lower, by simpa only [Nat.add_sub_cancel] using h_ratio⟩
  rw [← hA_n]
  exact (h_ind n hn le_rfl).1

end Thsis.Unit111

