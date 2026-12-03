import Statements.PutnamBench.Putnam1967B4

open Nat Topology Filter
open PutnamBench

namespace Thsis.Unit52

private lemma lockers_eq_odd_card (n : ℕ)
    (lockers : ℕ → Set.Icc 1 n → Bool)
    (hlockers0 : ∀ i : Set.Icc 1 n, lockers 0 i = false)
    (hlockersk : ∀ k ∈ Set.Icc 1 n, ∀ i : Set.Icc 1 n,
      lockers k i = if k ∣ i then !(lockers (k - 1) i) else (lockers (k - 1) i))
    (i : Set.Icc 1 n) :
    ∀ k ≤ n, (lockers k i = true) ↔ Odd (((Finset.Icc 1 k).filter (fun d => d ∣ (i : ℕ))).card) := by
  intro k hk
  induction k with
  | zero =>
    simp [hlockers0 i]
  | succ k ih =>
    have hk_le : k ≤ n := Nat.le_of_succ_le hk
    have hk_mem : k + 1 ∈ Set.Icc 1 n := ⟨Nat.succ_pos k, hk⟩
    have hstep := hlockersk (k + 1) hk_mem i
    simp only [Nat.add_sub_cancel] at hstep
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : k + 1 ∉ Finset.Icc 1 k := by
      simp only [Finset.mem_Icc]
      omega
    rw [hstep, hIcc, Finset.filter_insert]
    split_ifs with hd
    · have hnotmem' : k + 1 ∉ (Finset.Icc 1 k).filter (fun d => d ∣ (i : ℕ)) :=
        fun h => hnotmem (Finset.mem_filter.mp h).1
      rw [Finset.card_insert_of_notMem hnotmem']
      have hih := ih hk_le
      cases hval : lockers k i <;> simp [hval] at hih ⊢
      · exact hih.add_odd odd_one
      · exact hih.add_odd odd_one
    · exact ih hk_le

private lemma filter_Icc_eq_divisors {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    (Finset.Icc 1 n).filter (fun d => d ∣ m) = m.divisors := by
  ext d
  simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨_, _⟩, hd⟩
    exact ⟨hd, by omega⟩
  · rintro ⟨hd, _⟩
    have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hd (by omega)
    have hd_le : d ≤ m := Nat.le_of_dvd (by omega) hd
    exact ⟨⟨hd_pos, le_trans hd_le hmn⟩, hd⟩

private lemma odd_divisors_card_iff_sq {m : ℕ} (hm : 1 ≤ m) :
    Odd m.divisors.card ↔ ∃ j : ℕ, j ^ 2 = m := by
  let Slt := m.divisors.filter (fun d => d * d < m)
  let Sgt := m.divisors.filter (fun d => m < d * d)
  let Seq := m.divisors.filter (fun d => d * d = m)
  have hcard_eq : Slt.card = Sgt.card := by
    refine Finset.card_bij (fun d _ => m / d) ?_ ?_ ?_
    · intro d hd
      simp only [Slt, Sgt, Finset.mem_filter, Nat.mem_divisors] at hd ⊢
      rcases hd with ⟨⟨hd_dvd, hm0⟩, hlt⟩
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd (by omega)
      have hmul : d * (m / d) = m := Nat.mul_div_cancel' hd_dvd
      refine ⟨⟨Nat.div_dvd_of_dvd hd_dvd, hm0⟩, ?_⟩
      have hlt2 : d < m / d := by nlinarith
      nlinarith
    · intro d₁ hd₁ d₂ hd₂ heq
      simp only [Slt, Finset.mem_filter, Nat.mem_divisors] at hd₁ hd₂
      have h1 : d₁ * (m / d₁) = m := Nat.mul_div_cancel' hd₁.1.1
      have h2 : d₂ * (m / d₂) = m := Nat.mul_div_cancel' hd₂.1.1
      have hpos : 0 < m / d₁ := by
        by_contra h
        have h0 : m / d₁ = 0 := Nat.eq_zero_of_not_pos h
        rw [h0, mul_zero] at h1
        omega
      rw [heq] at h1
      nlinarith
    · intro e he
      simp only [Slt, Sgt, Finset.mem_filter, Nat.mem_divisors] at he ⊢
      rcases he with ⟨⟨he_dvd, hm0⟩, hgt⟩
      have he_pos : 0 < e := Nat.pos_of_dvd_of_pos he_dvd (by omega)
      have hmul : e * (m / e) = m := Nat.mul_div_cancel' he_dvd
      refine ⟨m / e, ⟨⟨Nat.div_dvd_of_dvd he_dvd, hm0⟩, ?_⟩, ?_⟩
      · have hlt2 : m / e < e := by nlinarith
        nlinarith
      · have hd_pos : 0 < m / e := by
          by_contra h
          have h0 : m / e = 0 := Nat.eq_zero_of_not_pos h
          rw [h0, mul_zero] at hmul
          omega
        exact Nat.div_eq_of_eq_mul_left hd_pos hmul.symm
  have hunion : m.divisors = Slt ∪ (Sgt ∪ Seq) := by
    ext d
    simp only [Slt, Sgt, Seq, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hd
      rcases lt_trichotomy (d * d) m with h | h | h
      · exact Or.inl ⟨hd, h⟩
      · exact Or.inr (Or.inr ⟨hd, h⟩)
      · exact Or.inr (Or.inl ⟨hd, h⟩)
    · rintro (⟨hd, _⟩ | ⟨hd, _⟩ | ⟨hd, _⟩) <;> exact hd
  have hdisj1 : Disjoint Slt (Sgt ∪ Seq) := by
    rw [Finset.disjoint_left]
    intro d hd1 hd2
    simp only [Slt, Sgt, Seq, Finset.mem_union, Finset.mem_filter] at hd1 hd2
    omega
  have hdisj2 : Disjoint Sgt Seq := by
    rw [Finset.disjoint_left]
    intro d hd1 hd2
    simp only [Sgt, Seq, Finset.mem_filter] at hd1 hd2
    omega
  have hcard : m.divisors.card = 2 * Slt.card + Seq.card := by
    rw [hunion, Finset.card_union_of_disjoint hdisj1, Finset.card_union_of_disjoint hdisj2, hcard_eq]
    omega
  rw [hcard]
  have hodd_iff : Odd (2 * Slt.card + Seq.card) ↔ Odd Seq.card := by
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨k - Slt.card, by omega⟩
    · rintro ⟨k, hk⟩
      exact ⟨Slt.card + k, by omega⟩
  rw [hodd_iff]
  constructor
  · intro hodd
    have hne : Seq.card ≠ 0 := by
      intro h0
      rw [h0] at hodd
      exact Nat.not_odd_zero hodd
    obtain ⟨j, hj⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
    simp only [Seq, Finset.mem_filter] at hj
    exact ⟨j, by linarith [hj.2]⟩
  · rintro ⟨j, hj⟩
    have hSeq : Seq = {j} := by
      ext d
      simp only [Seq, Finset.mem_filter, Nat.mem_divisors, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hd2⟩
        nlinarith
      · rintro rfl
        refine ⟨⟨⟨d, by linarith⟩, by omega⟩, by linarith⟩
    rw [hSeq, Finset.card_singleton]
    exact odd_one

/-- Unit 52: PutnamBench.putnam_1967_b4 (Putnam 1967 B4). Prove exactly this statement; do not change it. -/
theorem proof (n : ℕ)
(lockers : ℕ → Set.Icc 1 n → Bool)
(npos : n ≥ 1)
(hlockers0 : ∀ i : Set.Icc 1 n, lockers 0 i = false)
(hlockersk : ∀ k ∈ Set.Icc 1 n, ∀ i : Set.Icc 1 n, lockers k i = if k ∣ i then !(lockers (k - 1) i) else (lockers (k - 1) i))
: ∀ i : Set.Icc 1 n, lockers n i ↔ (∃ j : ℤ, j ^ 2 = i) := by
  intro i
  rw [lockers_eq_odd_card n lockers hlockers0 hlockersk i n le_rfl]
  rw [filter_Icc_eq_divisors i.2.1 i.2.2]
  rw [odd_divisors_card_iff_sq i.2.1]
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨(j : ℤ), by exact_mod_cast hj⟩
  · rintro ⟨j, hj⟩
    refine ⟨j.natAbs, ?_⟩
    have h1 : ((j.natAbs : ℤ) ^ 2) = j ^ 2 := Int.natAbs_sq j
    rw [hj] at h1
    exact_mod_cast h1

end Thsis.Unit52
