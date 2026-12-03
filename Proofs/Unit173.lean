import Statements.PutnamBench.Putnam1993B6

open PutnamBench

namespace Thsis.Unit173

private def Reachable (f : Fin 3 → Fin 3 → (Fin 3 → ℕ) → (Fin 3 → ℕ))
    (S₁ S₂ : Fin 3 → ℕ) : Prop :=
  ∃ (Ss : ℕ → (Fin 3 → ℕ)) (N : ℕ), Ss 0 = S₁ ∧ Ss N = S₂ ∧
    (∀ n : Fin N, ∃ i j : Fin 3, i ≠ j ∧ f i j (Ss n) = Ss ((n : ℕ) + 1))

private lemma reachable_refl (f : Fin 3 → Fin 3 → (Fin 3 → ℕ) → (Fin 3 → ℕ))
    (S : Fin 3 → ℕ) : Reachable f S S :=
  ⟨fun _ => S, 0, rfl, rfl, fun n => Fin.elim0 n⟩

private lemma reachable_step {f : Fin 3 → Fin 3 → (Fin 3 → ℕ) → (Fin 3 → ℕ)}
    {S₁ S₂ S₃ : Fin 3 → ℕ} {i j : Fin 3} (hij : i ≠ j) (hstep : f i j S₁ = S₂)
    (hrest : Reachable f S₂ S₃) : Reachable f S₁ S₃ := by
  rcases hrest with ⟨Ss, N, h0, hN, hsteps⟩
  refine ⟨fun n => match n with | 0 => S₁ | k + 1 => Ss k, N + 1, rfl, hN, ?_⟩
  intro ⟨n, hn⟩
  cases n with
  | zero => exact ⟨i, j, hij, by simpa [h0] using hstep⟩
  | succ k => exact hsteps ⟨k, Nat.lt_of_succ_lt_succ hn⟩

private lemma reachable_trans {f : Fin 3 → Fin 3 → (Fin 3 → ℕ) → (Fin 3 → ℕ)}
    {S₁ S₂ S₃ : Fin 3 → ℕ}
    (h12 : Reachable f S₁ S₂) (h23 : Reachable f S₂ S₃) : Reachable f S₁ S₃ := by
  rcases h12 with ⟨Ss₁, N₁, h10, h1N, hs1⟩
  rcases h23 with ⟨Ss₂, N₂, h20, h2N, hs2⟩
  refine ⟨fun n => if n ≤ N₁ then Ss₁ n else Ss₂ (n - N₁), N₁ + N₂, ?_, ?_, ?_⟩
  · simp [h10]
  · by_cases hN2 : N₂ = 0
    · subst hN2
      simp [h1N, h20 ▸ h2N]
    · have hgt : ¬(N₁ + N₂ ≤ N₁) := by omega
      simp [hgt, h2N]
  · intro ⟨n, hn⟩
    dsimp only
    by_cases hlt : n < N₁
    · have hle1 : n ≤ N₁ := Nat.le_of_lt hlt
      have hle2 : n + 1 ≤ N₁ := hlt
      simp only [hle1, hle2, ↓reduceIte]
      exact hs1 ⟨n, hlt⟩
    · have hge : N₁ ≤ n := Nat.le_of_not_lt hlt
      have hgt : ¬(n + 1 ≤ N₁) := by omega
      have hsub_lt : n - N₁ < N₂ := by omega
      have h1 : (if n ≤ N₁ then Ss₁ n else Ss₂ (n - N₁)) = Ss₂ (n - N₁) := by
        by_cases heq : n = N₁
        · subst heq
          simp [h1N, h20]
        · have hnotle : ¬(n ≤ N₁) := by omega
          simp [hnotle]
      have h2 : (if n + 1 ≤ N₁ then Ss₁ (n + 1) else Ss₂ (n + 1 - N₁)) = Ss₂ ((n - N₁) + 1) := by
        simp [hgt]
        congr 1
        omega
      rw [h1, h2]
      exact hs2 ⟨n - N₁, hsub_lt⟩

private lemma reduce_step_aux
    (f : Fin 3 → Fin 3 → (Fin 3 → ℕ) → (Fin 3 → ℕ))
    (hf : ∀ i j k : Fin 3, (i ≠ j ∧ i ≠ k ∧ j ≠ k) → ∀ S' : Fin 3 → ℕ,
      if S' i ≤ S' j then ((f i j S') i = 2 * S' i ∧ (f i j S') j = S' j - S' i ∧ (f i j S') k = S' k)
      else (f i j S' = S'))
    (i₀ i₁ i₂ : Fin 3) (hdist : i₀ ≠ i₁ ∧ i₀ ≠ i₂ ∧ i₁ ≠ i₂)
    (r : ℕ) :
    ∀ q : ℕ, 1 ≤ q → ∀ S : Fin 3 → ℕ,
      S i₀ ≥ 1 →
      S i₁ = q * S i₀ + r →
      S i₂ ≥ (q - 1) * S i₀ + 1 →
      ∃ S' : Fin 3 → ℕ, Reachable f S S' ∧ S' i₀ ≥ 1 ∧ S' i₁ = r ∧ S' i₂ ≥ 1 := by
  intro q
  induction q using Nat.strong_induction_on with
  | h q ih =>
    intro hq1 S ha hb hc
    by_cases hq_eq1 : q = 1
    · subst hq_eq1
      have hle : S i₀ ≤ S i₁ := by omega
      have hspec := hf i₀ i₁ i₂ hdist S
      rw [if_pos hle] at hspec
      refine ⟨f i₀ i₁ S, reachable_step hdist.1 rfl (reachable_refl f _), ?_, ?_, ?_⟩
      · omega
      · omega
      · omega
    · have hq_ge2 : 2 ≤ q := by omega
      by_cases hodd : q % 2 = 1
      · have hq_half_ge1 : 1 ≤ q / 2 := by omega
        have hq_half_lt : q / 2 < q := Nat.div_lt_self (by omega) (by norm_num)
        have hle : S i₀ ≤ S i₁ := by
          have : q * S i₀ ≥ 1 * S i₀ := Nat.mul_le_mul_right _ hq1
          omega
        have hspec := hf i₀ i₁ i₂ hdist S
        rw [if_pos hle] at hspec
        have hnext_a : (f i₀ i₁ S) i₀ ≥ 1 := by omega
        have hnext_b : (f i₀ i₁ S) i₁ = (q / 2) * (f i₀ i₁ S) i₀ + r := by
          rw [hspec.1, hspec.2.1, hb]
          have hq_div : q = 2 * (q / 2) + 1 := by omega
          have hmul : q * S i₀ = (q / 2) * (2 * S i₀) + S i₀ := by
            conv_lhs => rw [hq_div]
            ring
          omega
        have hnext_c : (f i₀ i₁ S) i₂ ≥ (q / 2 - 1) * (f i₀ i₁ S) i₀ + 1 := by
          rw [hspec.1, hspec.2.2]
          have hq_div : q - 1 = 2 * (q / 2) := by omega
          have hsub : q / 2 - 1 ≤ q / 2 := Nat.sub_le _ _
          nlinarith
        rcases ih (q / 2) hq_half_lt hq_half_ge1 (f i₀ i₁ S) hnext_a hnext_b hnext_c with
          ⟨S', hreach, ha', hb', hc'⟩
        exact ⟨S', reachable_step hdist.1 rfl hreach, ha', hb', hc'⟩
      · have heven : q % 2 = 0 := by omega
        have hq_half_ge1 : 1 ≤ q / 2 := by omega
        have hq_half_lt : q / 2 < q := Nat.div_lt_self (by omega) (by norm_num)
        have hdist' : i₀ ≠ i₂ ∧ i₀ ≠ i₁ ∧ i₂ ≠ i₁ := ⟨hdist.2.1, hdist.1, hdist.2.2.symm⟩
        have hle : S i₀ ≤ S i₂ := by
          have : (q - 1) * S i₀ ≥ 1 * S i₀ := Nat.mul_le_mul_right _ (by omega)
          omega
        have hspec := hf i₀ i₂ i₁ hdist' S
        rw [if_pos hle] at hspec
        have hnext_a : (f i₀ i₂ S) i₀ ≥ 1 := by omega
        have hnext_b : (f i₀ i₂ S) i₁ = (q / 2) * (f i₀ i₂ S) i₀ + r := by
          rw [hspec.1, hspec.2.2, hb]
          have hq_div : q = 2 * (q / 2) := by omega
          nlinarith
        have hnext_c : (f i₀ i₂ S) i₂ ≥ (q / 2 - 1) * (f i₀ i₂ S) i₀ + 1 := by
          rw [hspec.1, hspec.2.1]
          have hq_div : q = 2 * (q / 2) := by omega
          have h1 : (q - 1) * S i₀ = (q / 2 - 1) * (2 * S i₀) + S i₀ := by
            have hq2 : q - 1 = 2 * (q / 2 - 1) + 1 := by omega
            rw [hq2]; ring
          omega
        rcases ih (q / 2) hq_half_lt hq_half_ge1 (f i₀ i₂ S) hnext_a hnext_b hnext_c with
          ⟨S', hreach, ha', hb', hc'⟩
        exact ⟨S', reachable_step hdist'.1 rfl hreach, ha', hb', hc'⟩

/-- Unit 173: PutnamBench.putnam_1993_b6 (Putnam 1993 B6). Prove exactly this statement; do not change it. -/
theorem proof (S : Fin 3 → ℕ)
(f : Fin 3 → Fin 3 → (Fin 3 → ℕ) → (Fin 3 → ℕ))
(Spos : ∀ i : Fin 3, S i > 0)
(hf : ∀ i j k : Fin 3, (i ≠ j ∧ i ≠ k ∧ j ≠ k) → ∀ S' : Fin 3 → ℕ, if S' i ≤ S' j then ((f i j S') i = 2 * S' i ∧ (f i j S') j = S' j - S' i ∧ (f i j S') k = S' k) else (f i j S' = S'))
: ∃ (Ss : ℕ → (Fin 3 → ℕ)) (N : ℕ), Ss 0 = S ∧ (∃ i : Fin 3, Ss N i = 0) ∧ (∀ n : Fin N, ∃ i j : Fin 3, i ≠ j ∧ f i j (Ss n) = Ss ((n : ℕ) + 1)) := by
  have hmain : ∀ m : ℕ, ∀ S : Fin 3 → ℕ,
      (∀ i : Fin 3, S i > 0) →
      min (S 0) (min (S 1) (S 2)) ≤ m →
      ∃ S' : Fin 3 → ℕ, Reachable f S S' ∧ ∃ i : Fin 3, S' i = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro S hSpos hm
      have hsort : ∃ i₀ i₁ i₂ : Fin 3, (i₀ ≠ i₁ ∧ i₀ ≠ i₂ ∧ i₁ ≠ i₂) ∧
          S i₀ ≤ S i₁ ∧ S i₁ ≤ S i₂ := by
        rcases le_total (S 0) (S 1) with h01 | h10 <;>
        rcases le_total (S 1) (S 2) with h12 | h21 <;>
        rcases le_total (S 0) (S 2) with h02 | h20
        · exact ⟨0, 1, 2, by decide, h01, h12⟩
        · exact ⟨0, 1, 2, by decide, h01, h12⟩
        · exact ⟨0, 2, 1, by decide, h02, h21⟩
        · exact ⟨2, 0, 1, by decide, h20, h01⟩
        · exact ⟨1, 0, 2, by decide, h10, h02⟩
        · exact ⟨1, 2, 0, by decide, h12, h20⟩
        · exact ⟨2, 1, 0, by decide, h21, h10⟩
        · exact ⟨2, 1, 0, by decide, h21, h10⟩
      rcases hsort with ⟨i₀, i₁, i₂, hdist, h01, h12⟩
      have hall : ∀ k : Fin 3, S i₀ ≤ S k := by
        intro k
        rcases hdist with ⟨h01d, h02d, h12d⟩
        fin_cases i₀ <;> fin_cases i₁ <;> fin_cases i₂ <;> fin_cases k <;>
          first | contradiction | exact le_rfl | exact h01 | exact (le_trans h01 h12)
      have hmin_eq : S i₀ ≤ m := by
        have hle_min : S i₀ ≤ min (S 0) (min (S 1) (S 2)) :=
          le_min (hall 0) (le_min (hall 1) (hall 2))
        exact le_trans hle_min hm
      let q := S i₁ / S i₀
      let r := S i₁ % S i₀
      have ha_pos : S i₀ ≥ 1 := hSpos i₀
      have hq1 : 1 ≤ q := Nat.div_pos h01 ha_pos
      have hdiv_eq : S i₁ = q * S i₀ + r := by
        dsimp only [q, r]
        have := Nat.div_add_mod (S i₁) (S i₀)
        rw [Nat.mul_comm] at this
        exact this.symm
      have hc_ge : S i₂ ≥ (q - 1) * S i₀ + 1 := by
        have hqmul : q * S i₀ ≤ S i₁ := by
          rw [hdiv_eq]
          exact Nat.le_add_right _ _
        have h1 : (q - 1) * S i₀ + S i₀ = q * S i₀ := by
          rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hq1]
        omega
      rcases reduce_step_aux f hf i₀ i₁ i₂ hdist r q hq1 S ha_pos hdiv_eq hc_ge with
        ⟨S₁, hreach1, ha1, hb1, hc1⟩
      by_cases hr0 : r = 0
      · exact ⟨S₁, hreach1, i₁, hb1.trans hr0⟩
      · have hr_pos : r > 0 := Nat.pos_of_ne_zero hr0
        have hS₁pos : ∀ k : Fin 3, S₁ k > 0 := by
          intro k
          rcases hdist with ⟨h01d, h02d, h12d⟩
          fin_cases i₀ <;> fin_cases i₁ <;> fin_cases i₂ <;> fin_cases k <;>
            first | contradiction | omega
        have hr_lt : r < S i₀ := Nat.mod_lt (S i₁) ha_pos
        have hr_lt_m : r < m := lt_of_lt_of_le hr_lt hmin_eq
        have hmin₁ : min (S₁ 0) (min (S₁ 1) (S₁ 2)) ≤ r := by
          rw [← hb1]
          fin_cases i₁
          · exact min_le_left _ _
          · exact le_trans (min_le_right _ _) (min_le_left _ _)
          · exact le_trans (min_le_right _ _) (min_le_right _ _)
        rcases ih r hr_lt_m S₁ hS₁pos hmin₁ with ⟨S₂, hreach2, hzero⟩
        exact ⟨S₂, reachable_trans hreach1 hreach2, hzero⟩
  rcases hmain (min (S 0) (min (S 1) (S 2))) S Spos le_rfl with ⟨S', ⟨Ss, N, h0, hN, hsteps⟩, i, hi⟩
  exact ⟨Ss, N, h0, ⟨i, hN ▸ hi⟩, hsteps⟩

end Thsis.Unit173
