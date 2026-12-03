import Statements.PutnamBench.Putnam1992A5

open Topology Filter Nat Function
open PutnamBench

namespace Thsis.Unit163

/-- Unit 163: PutnamBench.putnam_1992_a5 (Putnam 1992 A5). Prove exactly this statement; do not change it. -/
theorem proof (a : ℕ → ℕ)
  (ha : a = fun n ↦ ite (Even {i | (digits 2 n).get i = 1}.ncard) 0 1) :
  ¬∃ k > 0, ∃ m > 0, ∀ j ≤ m - 1,
    a (k + j) = a (k + m + j) ∧ a (k + m + j) = a (k + 2 * m + j) := by
  have ha_val : ∀ n, a n = 0 ∨ a n = 1 := by
    intro n
    rw [ha]
    dsimp only
    split_ifs <;> simp
  have hncard_cons : ∀ (d : ℕ) (l : List ℕ),
      {i : Fin (d :: l).length | (d :: l).get i = 1}.ncard =
        (if d = 1 then 1 else 0) + {i : Fin l.length | l.get i = 1}.ncard := by
    intro d l
    have h1 : ∀ (m : List ℕ), {i : Fin m.length | m.get i = 1}.ncard =
        ∑ i : Fin m.length, if m.get i = 1 then 1 else 0 := by
      intro m
      have heq : {i : Fin m.length | m.get i = 1} =
          ↑(Finset.univ.filter (fun i : Fin m.length => m.get i = 1)) := by
        ext i; simp
      rw [heq, Set.ncard_coe_finset, Finset.card_filter]
    rw [h1 (d :: l), h1 l]
    change (∑ i : Fin (l.length + 1), if (d :: l).get i = 1 then 1 else 0) = _
    rw [Fin.sum_univ_succ]
    simp
    rfl
  have ha_even : ∀ n, a (2 * n) = a n := by
    intro n
    rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn
    · simp
    · have hdig : digits 2 (2 * n) = 0 :: digits 2 n := by
        rw [Nat.digits_def' (by norm_num) (by omega)]
        simp [Nat.mul_div_right n (by norm_num : 0 < 2)]
      rw [ha]
      dsimp only
      rw [hdig, hncard_cons]
      simp
  have ha_odd : ∀ n, a (2 * n + 1) = 1 - a n := by
    intro n
    have hdig : digits 2 (2 * n + 1) = 1 :: digits 2 n := by
      rw [Nat.digits_def' (by norm_num) (by omega)]
      simp [show (2 * n + 1) % 2 = 1 by omega, show (2 * n + 1) / 2 = n by omega]
    rw [ha]
    dsimp only
    rw [hdig, hncard_cons]
    simp only [↓reduceIte, add_comm 1, Nat.even_add_one]
    split_ifs <;> rfl
  have hno_unit : ∀ x : ℕ, ¬(a x = a (x + 1) ∧ a (x + 1) = a (x + 2)) := by
    intro x ⟨h1, h2⟩
    rcases Nat.even_or_odd x with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · have he := ha_even r
      have ho := ha_odd r
      rw [show r + r = 2 * r by omega] at h1
      rcases ha_val r with hr | hr <;> omega
    · have he := ha_even (r + 1)
      have ho := ha_odd r
      rw [show 2 * r + 1 + 1 = 2 * (r + 1) by omega,
        show 2 * r + 1 + 2 = 2 * (r + 1) + 1 by omega] at h2
      have ho' := ha_odd (r + 1)
      rcases ha_val (r + 1) with hr | hr <;> omega
  have hmain : ∀ m > 0, ∀ k : ℕ, ¬∀ j ≤ m - 1,
      a (k + j) = a (k + m + j) ∧ a (k + m + j) = a (k + 2 * m + j) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hm k hblock
      rcases Nat.even_or_odd m with ⟨m', rfl⟩ | ⟨r, rfl⟩
      · have hm' : 0 < m' := by omega
        have hm'_lt : m' < m' + m' := by omega
        apply ih m' hm'_lt hm' (k / 2)
        intro j hj
        have h2j : 2 * j ≤ (m' + m') - 1 := by omega
        have hb := hblock (2 * j) h2j
        rcases Nat.even_or_odd k with ⟨k', rfl⟩ | ⟨k', rfl⟩
        · have hk2 : (k' + k') / 2 = k' := by omega
          rw [hk2]
          simpa [show k' + k' + 2 * j = 2 * (k' + j) by omega,
            show k' + k' + (m' + m') + 2 * j = 2 * (k' + m' + j) by omega,
            show k' + k' + 2 * (m' + m') + 2 * j = 2 * (k' + 2 * m' + j) by omega,
            ha_even] using hb
        · have hk2 : (2 * k' + 1) / 2 = k' := by omega
          rw [hk2]
          simp only [show 2 * k' + 1 + 2 * j = 2 * (k' + j) + 1 by omega,
            show 2 * k' + 1 + (m' + m') + 2 * j = 2 * (k' + m' + j) + 1 by omega,
            show 2 * k' + 1 + 2 * (m' + m') + 2 * j = 2 * (k' + 2 * m' + j) + 1 by omega,
            ha_odd] at hb
          rcases ha_val (k' + j) with h1 | h1 <;>
            rcases ha_val (k' + m' + j) with h2 | h2 <;>
            rcases ha_val (k' + 2 * m' + j) with h3 | h3 <;> omega
      · rcases eq_or_ne r 0 with rfl | hr0
        · apply hno_unit k
          simpa using hblock 0 (by omega)
        · rcases eq_or_ne r 1 with rfl | hr1
          · rcases Nat.even_or_odd k with ⟨k', rfl⟩ | ⟨k', rfl⟩
            · have h0 : a (2 * k') = a (2 * (k' + 1) + 1) := by
                convert (hblock 0 (by omega)).1 using 2 <;> omega
              have h1 : a (2 * k' + 1) = a (2 * (k' + 2)) := by
                convert (hblock 1 (by omega)).1 using 2 <;> omega
              have h2 : a (2 * (k' + 1)) = a (2 * (k' + 2) + 1) := by
                convert (hblock 2 (by omega)).1 using 2 <;> omega
              rw [ha_even, ha_odd] at h0 h1 h2
              rcases ha_val k' with hk' | hk' <;>
                rcases ha_val (k' + 1) with hk1 | hk1 <;>
                rcases ha_val (k' + 2) with hk2 | hk2 <;> omega
            · have h0 : a (2 * (k' + 2)) = a (2 * (k' + 3) + 1) := by
                convert (hblock 0 (by omega)).2 using 2 <;> omega
              have h1 : a (2 * (k' + 1)) = a (2 * (k' + 2) + 1) := by
                convert (hblock 1 (by omega)).1 using 2 <;> omega
              have h2 : a (2 * (k' + 1) + 1) = a (2 * (k' + 3)) := by
                convert (hblock 2 (by omega)).1 using 2 <;> omega
              rw [ha_even, ha_odd] at h0 h1 h2
              rcases ha_val (k' + 1) with hk1 | hk1 <;>
                rcases ha_val (k' + 2) with hk2 | hk2 <;>
                rcases ha_val (k' + 3) with hk3 | hk3 <;> omega
          · have hr2 : 2 ≤ r := by omega
            rcases Nat.even_or_odd k with ⟨k', rfl⟩ | ⟨k', rfl⟩
            · have h1 := hblock 1 (by omega)
              have h2 := hblock 2 (by omega)
              have h3 := hblock 3 (by omega)
              have h4 := hblock 4 (by omega)
              simp only [show k' + k' + 1 = 2 * k' + 1 by omega,
                show k' + k' + (2 * r + 1) + 1 = 2 * (k' + r + 1) by omega,
                show k' + k' + 2 = 2 * (k' + 1) by omega,
                show k' + k' + (2 * r + 1) + 2 = 2 * (k' + r + 1) + 1 by omega,
                show k' + k' + 3 = 2 * (k' + 1) + 1 by omega,
                show k' + k' + (2 * r + 1) + 3 = 2 * (k' + r + 2) by omega,
                show k' + k' + 4 = 2 * (k' + 2) by omega,
                show k' + k' + (2 * r + 1) + 4 = 2 * (k' + r + 2) + 1 by omega,
                ha_even, ha_odd] at h1 h2 h3 h4
              apply hno_unit k'
              rcases ha_val k' with hk0 | hk0 <;>
                rcases ha_val (k' + 1) with hk1 | hk1 <;>
                rcases ha_val (k' + 2) with hk2 | hk2 <;>
                rcases ha_val (k' + r + 1) with hr1' | hr1' <;>
                rcases ha_val (k' + r + 2) with hr2' | hr2' <;> omega
            · have h0 := hblock 0 (by omega)
              have h1 := hblock 1 (by omega)
              have h2 := hblock 2 (by omega)
              have h3 := hblock 3 (by omega)
              simp only [show 2 * k' + 1 + 0 = 2 * k' + 1 by omega,
                show 2 * k' + 1 + (2 * r + 1) + 0 = 2 * (k' + r + 1) by omega,
                show 2 * k' + 1 + 1 = 2 * (k' + 1) by omega,
                show 2 * k' + 1 + (2 * r + 1) + 1 = 2 * (k' + r + 1) + 1 by omega,
                show 2 * k' + 1 + 2 = 2 * (k' + 1) + 1 by omega,
                show 2 * k' + 1 + (2 * r + 1) + 2 = 2 * (k' + r + 2) by omega,
                show 2 * k' + 1 + 3 = 2 * (k' + 2) by omega,
                show 2 * k' + 1 + (2 * r + 1) + 3 = 2 * (k' + r + 2) + 1 by omega,
                ha_even, ha_odd] at h0 h1 h2 h3
              apply hno_unit k'
              rcases ha_val k' with hk0 | hk0 <;>
                rcases ha_val (k' + 1) with hk1 | hk1 <;>
                rcases ha_val (k' + 2) with hk2 | hk2 <;>
                rcases ha_val (k' + r + 1) with hr1' | hr1' <;>
                rcases ha_val (k' + r + 2) with hr2' | hr2' <;> omega
  rintro ⟨k, _, m, hm, hblock⟩
  exact hmain m hm k hblock

end Thsis.Unit163

