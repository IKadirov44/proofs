import Statements.PutnamBench.Putnam1987B6

open MvPolynomial Real Nat Filter Topology
open PutnamBench

namespace Thsis.Unit149

/-- Unit 149: PutnamBench.putnam_1987_b6 (Putnam 1987 B6). Prove exactly this statement; do not change it. -/
theorem proof (p : ℕ)
    (F : Type*) [Field F] [Fintype F]
    (S : Set F)
    (hp : Odd p ∧ Nat.Prime p)
    (Fcard : Fintype.card F = p ^ 2)
    (Snz : ∀ x ∈ S, x ≠ 0)
    (Scard : S.ncard = ((p : ℤ) ^ 2 - 1) / 2)
    (hS : ∀ a : F, a ≠ 0 → Xor' (a ∈ S) (-a ∈ S)) :
    (Even ((S ∩ {x | ∃ a ∈ S, x = 2 * a}).ncard)) := by
  classical
  have hp_pos : 0 < p := hp.2.pos
  have hp_gt2 : 2 < p := by
    rcases hp with ⟨⟨k, hk⟩, hprime⟩
    have h2 : p ≠ 2 := by
      intro h
      rw [h] at hk
      omega
    have h1 : p ≠ 1 := hprime.ne_one
    have h0 : p ≠ 0 := hprime.ne_zero
    omega
  haveI : CharP F p := by
    have hchar_dvd : ringChar F ∣ Fintype.card F := by
      have h0 : (Fintype.card F : F) = 0 := by simp
      exact ringChar.spec F (Fintype.card F) |>.mp h0
    rw [Fcard] at hchar_dvd
    have hchar_prime : Nat.Prime (ringChar F) := CharP.char_is_prime F (ringChar F)
    have hring : ringChar F = p := (hp.2.eq_one_or_self_of_dvd _ (hchar_prime.dvd_of_dvd_pow hchar_dvd)).resolve_left hchar_prime.ne_one
    rw [← hring]
    exact ringChar.charP F
  have h2_ne : (2 : F) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff F p 2).mp (by simpa using h)
    have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    omega
  let u : Fˣ := Units.mk0 (2 : F) h2_ne
  let S₁ : Set Fˣ := {x : Fˣ | (x : F) ∈ S}
  have hS₁ : ∀ x : Fˣ, Xor' (x ∈ S₁) (-x ∈ S₁) := by
    intro x
    simpa [S₁] using hS x x.ne_zero
  have hncard_eq : (S ∩ {x | ∃ a ∈ S, x = 2 * a}).ncard =
      (S₁ ∩ {x : Fˣ | ∃ a ∈ S₁, x = u * a}).ncard := by
    let e : {x : F // x ∈ S ∩ {x | ∃ a ∈ S, x = 2 * a}} ≃
        {x : Fˣ // x ∈ S₁ ∩ {x : Fˣ | ∃ a ∈ S₁, x = u * a}} :=
      { toFun := fun ⟨x, hx⟩ =>
          ⟨Units.mk0 x (Snz x hx.1), by
            refine ⟨hx.1, ?_⟩
            rcases hx.2 with ⟨a, ha, rfl⟩
            exact ⟨Units.mk0 a (Snz a ha), ha, by ext; simp [u]⟩⟩
        invFun := fun ⟨x, hx⟩ =>
          ⟨x, by
            refine ⟨hx.1, ?_⟩
            rcases hx.2 with ⟨a, ha, rfl⟩
            exact ⟨a, ha, by simp [u]⟩⟩
        left_inv := fun ⟨x, _⟩ => by ext; simp
        right_inv := fun ⟨x, _⟩ => by ext; simp }
    exact Nat.card_congr e
  have hparity : ∀ A B : Set Fˣ,
      (∀ x : Fˣ, Xor' (x ∈ A) (-x ∈ A)) →
      (∀ x : Fˣ, Xor' (x ∈ B) (-x ∈ B)) →
      ((A ∩ {x : Fˣ | ∃ a ∈ A, x = u * a}).ncard : ZMod 2) =
        ((B ∩ {x : Fˣ | ∃ a ∈ B, x = u * a}).ncard : ZMod 2) := by
    intro A B hA hB
    let AF : Finset Fˣ := A.toFinset
    let BF : Finset Fˣ := B.toFinset
    let σ : Fˣ → Fˣ := fun y => if u * y ∈ A then u * y else -(u * y)
    let τ : Fˣ → Fˣ := fun y => if σ y ∈ B then σ y else -(σ y)
    have hσ_mem : ∀ y ∈ AF, σ y ∈ AF := by
      intro y _
      simp only [AF, Set.mem_toFinset, σ]
      by_cases h : u * y ∈ A
      · simp [h]
      · simp only [h, ↓reduceIte]
        rcases hA (u * y) with ⟨_, _⟩ | ⟨h2, _⟩
        · contradiction
        · exact h2
    have hσ_inj : Set.InjOn σ (AF : Set Fˣ) := by
      intro y₁ hy₁ y₂ hy₂ heq
      simp only [AF, Finset.mem_coe, Set.mem_toFinset] at hy₁ hy₂
      have hsq : u * y₁ = u * y₂ ∨ u * y₁ = -(u * y₂) := by
        dsimp only [σ] at heq
        split_ifs at heq
        · left; exact heq
        · right; exact heq
        · right; exact neg_eq_iff_eq_neg.mp heq
        · left; exact neg_inj.mp heq
      rcases hsq with h | h
      · exact mul_left_cancel h
      · have hneg : y₁ = -y₂ := mul_left_cancel (by simpa [mul_neg] using h)
        exfalso
        rw [hneg] at hy₁
        rcases hA y₂ with ⟨_, hna⟩ | ⟨_, hna⟩
        · exact hna hy₁
        · exact hna hy₂
    have hσ_image : AF.image σ = AF := by
      apply Finset.eq_of_subset_of_card_le
      · intro z hz
        rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
        exact hσ_mem y hy
      · rw [Finset.card_image_of_injOn hσ_inj]
    let δ : Fˣ → ZMod 2 := fun y => if u * y ∈ A then 0 else 1
    have hcard_form : ∀ C : Set Fˣ,
        (C ∩ {x : Fˣ | ∃ a ∈ C, x = u * a}).ncard =
          (C.toFinset.filter (fun x => u⁻¹ * x ∈ C)).card := by
      intro C
      rw [← Set.ncard_coe_finset]
      congr 1
      ext x
      simp only [Finset.coe_filter, Set.mem_inter_iff, Set.mem_setOf_eq,
        Set.mem_toFinset]
      constructor
      · rintro ⟨hx, a, ha, rfl⟩
        simpa [hx] using ha
      · rintro ⟨hx, hux⟩
        exact ⟨hx, u⁻¹ * x, hux, by simp⟩
    have hsum_of : ∀ (C : Set Fˣ) (hC : ∀ x : Fˣ, Xor' (x ∈ C) (-x ∈ C)),
        ((C ∩ {x : Fˣ | ∃ a ∈ C, x = u * a}).ncard : ZMod 2) = ∑ y ∈ AF, (1 + δ y) := by
      intro C hC
      let CF : Finset Fˣ := C.toFinset
      let τC : Fˣ → Fˣ := fun y => if σ y ∈ C then σ y else -(σ y)
      have hτC_mem : ∀ y ∈ AF, τC y ∈ CF := by
        intro y _
        simp only [CF, Set.mem_toFinset, τC]
        by_cases h : σ y ∈ C
        · simp [h]
        · simp only [h, ↓reduceIte]
          rcases hC (σ y) with ⟨_, _⟩ | ⟨h2, _⟩
          · contradiction
          · exact h2
      have hτC_inj : Set.InjOn τC (AF : Set Fˣ) := by
        intro y₁ hy₁ y₂ hy₂ heq
        have hsq : σ y₁ = σ y₂ ∨ σ y₁ = -(σ y₂) := by
          dsimp only [τC] at heq
          split_ifs at heq
          · left; exact heq
          · right; exact heq
          · right; exact neg_eq_iff_eq_neg.mp heq
          · left; exact neg_inj.mp heq
        rcases hsq with h | h
        · exact hσ_inj hy₁ hy₂ h
        · exfalso
          have h1 : σ y₁ ∈ AF := hσ_mem y₁ hy₁
          have h2 : σ y₂ ∈ AF := hσ_mem y₂ hy₂
          simp only [AF, Set.mem_toFinset] at h1 h2
          rw [h] at h1
          rcases hA (σ y₂) with ⟨_, hna⟩ | ⟨_, hna⟩
          · exact hna h1
          · exact hna h2
      have hτC_image : AF.image τC = CF := by
        ext z
        rw [Finset.mem_image]
        constructor
        · rintro ⟨y, hy, rfl⟩
          exact hτC_mem y hy
        · intro hz
          have hzC : z ∈ C := by simpa [CF] using hz
          have hw : z ∈ AF ∨ -z ∈ AF := by
            simp only [AF, Set.mem_toFinset]
            rcases hA z with ⟨ha, _⟩ | ⟨ha, _⟩
            · left; exact ha
            · right; exact ha
          rcases hw with hw | hw
          · rw [← hσ_image, Finset.mem_image] at hw
            rcases hw with ⟨y, hy, hyz⟩
            refine ⟨y, hy, ?_⟩
            dsimp only [τC]
            rw [hyz]
            simp [hzC]
          · rw [← hσ_image, Finset.mem_image] at hw
            rcases hw with ⟨y, hy, hyz⟩
            refine ⟨y, hy, ?_⟩
            dsimp only [τC]
            rw [hyz]
            have hnz : -z ∉ C := by
              intro h
              rcases hC z with ⟨_, hnb⟩ | ⟨_, hnb⟩
              · exact hnb h
              · exact hnb hzC
            simp [hnz]
      let εC : Fˣ → ZMod 2 := fun y => if y ∈ C then 0 else 1
      have hτC_cond : ∀ y : Fˣ,
          (if u⁻¹ * τC y ∈ C then (1 : ZMod 2) else 0) = 1 + εC (σ y) + εC y + δ y := by
        intro y
        have hC_xor := hC y
        have hC_iff : -y ∈ C ↔ y ∉ C := by
          constructor
          · intro hny hy
            rcases hC_xor with ⟨_, h⟩ | ⟨_, h⟩
            · exact h hny
            · exact h hy
          · intro hy
            rcases hC_xor with ⟨h, _⟩ | ⟨h, _⟩
            · exact absurd h hy
            · exact h
        dsimp only [τC, σ, εC, δ]
        by_cases h1 : u * y ∈ A
        · simp only [h1, ↓reduceIte]
          by_cases h2 : u * y ∈ C <;> by_cases h3 : y ∈ C
          · simp [h2, h3]
          · simp [h2, h3, show (1 : ZMod 2) + 1 = 0 from rfl]
          · simp [h2, h3, hC_iff, mul_neg, show (1 : ZMod 2) + 1 = 0 from rfl]
          · simp [h2, h3, hC_iff, mul_neg, show (1 : ZMod 2) + 1 = 0 from rfl]
        · simp only [h1, ↓reduceIte]
          by_cases h2 : -(u * y) ∈ C <;> by_cases h3 : y ∈ C
          · simp [h2, h3, hC_iff, mul_neg, show (1 : ZMod 2) + 1 = 0 from rfl]
          · simp [h2, h3, hC_iff, mul_neg, show (1 : ZMod 2) + 1 = 0 from rfl]
          · simp [h2, h3, show (1 : ZMod 2) + 1 = 0 from rfl]
          · simp [h2, h3, show (1 : ZMod 2) + 1 = 0 from rfl]
      rw [hcard_form C, Finset.card_filter, Nat.cast_sum]
      simp_rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      change (∑ x ∈ CF, if u⁻¹ * x ∈ C then (1 : ZMod 2) else 0) = ∑ y ∈ AF, (1 + δ y)
      rw [← hτC_image, Finset.sum_image hτC_inj]
      simp_rw [hτC_cond]
      have hsum_eq : ∑ y ∈ AF, εC (σ y) = ∑ y ∈ AF, εC y := by
        conv_rhs => rw [← hσ_image, Finset.sum_image hσ_inj]
      calc ∑ y ∈ AF, (1 + εC (σ y) + εC y + δ y)
          = ∑ y ∈ AF, (1 + δ y) + (∑ y ∈ AF, εC (σ y) + ∑ y ∈ AF, εC y) := by
            simp only [Finset.sum_add_distrib]
            ring
        _ = ∑ y ∈ AF, (1 + δ y) + (2 * ∑ y ∈ AF, εC y) := by
            rw [hsum_eq, two_mul]
        _ = ∑ y ∈ AF, (1 + δ y) := by
            have h2z : (2 : ZMod 2) = 0 := rfl
            simp [h2z]
    exact (hsum_of A hA).trans (hsum_of B hB).symm
  let H : Subgroup Fˣ := Subgroup.closure {u, -1}
  have huH : u ∈ H := Subgroup.subset_closure (by simp)
  have hneg1H : (-1 : Fˣ) ∈ H := Subgroup.subset_closure (by simp)
  have hcard_quot_even : Even (Fintype.card (Fˣ ⧸ H)) := by
    have : Fact (Nat.Prime p) := ⟨hp.2⟩
    let f : (ZMod p)ˣ →* Fˣ := Units.map (ZMod.castHom (dvd_refl p) F).toMonoidHom
    have h2_zmod_ne : (2 : ZMod p) ≠ 0 := by
      intro h
      have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
      have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
      omega
    have hH_le : H ≤ f.range := by
      rw [Subgroup.closure_le]
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · refine ⟨Units.mk0 (2 : ZMod p) h2_zmod_ne, ?_⟩
        ext
        simp [f, u, map_ofNat]
      · refine ⟨-1, ?_⟩
        ext
        simp [f]
    have hdvd_range : Fintype.card H ∣ Fintype.card f.range := by
      simpa [Nat.card_eq_fintype_card] using Subgroup.card_dvd_of_le hH_le
    have hdvd_zmod : Fintype.card f.range ∣ Fintype.card (ZMod p)ˣ := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
      rw [← Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv]
      exact Subgroup.card_quotient_dvd_card f.ker
    have hdvd_p1 : Fintype.card H ∣ p - 1 := by
      have hcard_zmod : Fintype.card (ZMod p)ˣ = p - 1 := by
        rw [ZMod.card_units_eq_totient, Nat.totient_prime hp.2]
      exact hcard_zmod ▸ hdvd_range.trans hdvd_zmod
    have hmul : Fintype.card (Fˣ ⧸ H) * Fintype.card H = p ^ 2 - 1 := by
      have h1 := Subgroup.card_mul_index H
      have h2 : Nat.card Fˣ = p ^ 2 - 1 := by
        rw [Nat.card_eq_fintype_card, Fintype.card_units, Fcard]
      simpa [Nat.card_eq_fintype_card, Subgroup.index_eq_card, mul_comm] using h1.trans h2
    rcases hdvd_p1 with ⟨m, hm⟩
    have hp2_eq : p ^ 2 - 1 = (p - 1) * (p + 1) := by
      zify [hp_pos, show 1 ≤ p ^ 2 by nlinarith]
      ring
    rw [hp2_eq, hm] at hmul
    have hH_pos : 0 < Fintype.card H := Fintype.card_pos
    have hq_eq : Fintype.card (Fˣ ⧸ H) = m * (p + 1) := by
      have hmul' : Fintype.card (Fˣ ⧸ H) * Fintype.card H = (m * (p + 1)) * Fintype.card H := by
        linarith
      exact Nat.eq_of_mul_eq_mul_right hH_pos hmul'
    rw [hq_eq]
    have hp1_even : Even (p + 1) := by
      rcases hp.1 with ⟨k, rfl⟩
      exact ⟨k + 1, by omega⟩
    exact hp1_even.mul_left m
  let S₀ : Set Fˣ := {x : Fˣ | (QuotientGroup.mk (s := H) x).out⁻¹ * x ∈ S₁}
  have hS₀ : ∀ x : Fˣ, Xor' (x ∈ S₀) (-x ∈ S₀) := by
    intro x
    have hmk : QuotientGroup.mk (s := H) (-x) = QuotientGroup.mk (s := H) x := by
      rw [QuotientGroup.eq]
      have heq : (-x)⁻¹ * x = -1 := by
        rw [← neg_one_mul x, mul_inv_rev]
        simp
      rw [heq]
      exact hneg1H
    simp only [S₀, Set.mem_setOf_eq, hmk]
    have hneg_mul : (QuotientGroup.mk (s := H) x).out⁻¹ * (-x) =
        -((QuotientGroup.mk (s := H) x).out⁻¹ * x) := by rw [mul_neg]
    rw [hneg_mul]
    exact hS₁ ((QuotientGroup.mk (s := H) x).out⁻¹ * x)
  have hS₀_even : Even ((S₀ ∩ {x : Fˣ | ∃ a ∈ S₀, x = u * a}).ncard) := by
    let T_H : Set H := {h : H | (h : Fˣ) ∈ S₁ ∧ u⁻¹ * (h : Fˣ) ∈ S₁}
    let e : {x : Fˣ // x ∈ S₀ ∩ {x : Fˣ | ∃ a ∈ S₀, x = u * a}} ≃ (Fˣ ⧸ H) × T_H :=
      { toFun := fun ⟨x, hx⟩ =>
          let q := QuotientGroup.mk (s := H) x
          have hmemH : q.out⁻¹ * x ∈ H := QuotientGroup.eq.mp (QuotientGroup.out_eq' q)
          ⟨q, ⟨⟨q.out⁻¹ * x, hmemH⟩, hx.1, by
            rcases hx.2 with ⟨a, ha, rfl⟩
            have hmk_a : QuotientGroup.mk (s := H) a = QuotientGroup.mk (s := H) (u * a) := by
              rw [QuotientGroup.eq]
              have heq : a⁻¹ * (u * a) = u := by
                rw [mul_comm u a, ← mul_assoc, inv_mul_cancel, one_mul]
              rw [heq]
              exact huH
            dsimp only [S₀, Set.mem_ofPred_eq] at ha
            rw [hmk_a] at ha
            change u⁻¹ * (q.out⁻¹ * (u * a)) ∈ S₁
            have heq : u⁻¹ * (q.out⁻¹ * (u * a)) = q.out⁻¹ * a := by
              rw [mul_left_comm, ← mul_assoc u⁻¹, inv_mul_cancel, one_mul]
            rw [heq]
            exact ha⟩⟩
        invFun := fun ⟨q, ⟨⟨h, hh⟩, hmem⟩⟩ =>
          ⟨q.out * h, by
            have hmk : QuotientGroup.mk (s := H) (q.out * h) = q := by
              have h1 : QuotientGroup.mk (s := H) (q.out * h) = QuotientGroup.mk (s := H) q.out := by
                rw [QuotientGroup.eq]
                have heq : (q.out * h)⁻¹ * q.out = h⁻¹ := by group
                rw [heq]
                exact H.inv_mem hh
              exact h1.trans (QuotientGroup.out_eq' q)
            refine Set.mem_inter (by simp [S₀, hmk, hmem.1]) ⟨u⁻¹ * (q.out * h), ?_, by simp⟩
            have hmk2 : QuotientGroup.mk (s := H) (u⁻¹ * (q.out * h)) = q := by
              have h1 : QuotientGroup.mk (s := H) (u⁻¹ * (q.out * h)) = QuotientGroup.mk (s := H) (q.out * h) := by
                rw [QuotientGroup.eq]
                have heq : (u⁻¹ * (q.out * h))⁻¹ * (q.out * h) = u := by
                  rw [mul_inv_rev, inv_inv, mul_comm (q.out * h)⁻¹ u, mul_assoc, inv_mul_cancel, mul_one]
                rw [heq]
                exact huH
              exact h1.trans hmk
            simp only [S₀, Set.mem_ofPred_eq, hmk2]
            change q.out⁻¹ * (u⁻¹ * (q.out * h)) ∈ S₁
            have heq : q.out⁻¹ * (u⁻¹ * (q.out * h)) = u⁻¹ * h := by
              rw [mul_left_comm, ← mul_assoc q.out⁻¹, inv_mul_cancel, one_mul]
            rw [heq]
            exact hmem.2⟩
        left_inv := fun ⟨x, _⟩ => by
          apply Subtype.ext
          exact mul_inv_cancel_left _ x
        right_inv := fun ⟨q, ⟨⟨h, hh⟩, hmem⟩⟩ => by
          have hmk : QuotientGroup.mk (s := H) (q.out * h) = q := by
            have h1 : QuotientGroup.mk (s := H) (q.out * h) = QuotientGroup.mk (s := H) q.out := by
              rw [QuotientGroup.eq]
              have heq : (q.out * h)⁻¹ * q.out = h⁻¹ := by group
              rw [heq]
              exact H.inv_mem hh
            exact h1.trans (QuotientGroup.out_eq' q)
          apply Prod.ext
          · exact hmk
          · apply Subtype.ext
            ext
            dsimp only
            rw [hmk]
            simp }
    have hcard_mul : (S₀ ∩ {x : Fˣ | ∃ a ∈ S₀, x = u * a}).ncard =
        Fintype.card (Fˣ ⧸ H) * T_H.ncard := by
      rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, Nat.card_congr e,
        Nat.card_prod, Nat.card_eq_fintype_card]
    rw [hcard_mul]
    exact hcard_quot_even.mul_right _
  have hmod2 : ((S₁ ∩ {x : Fˣ | ∃ a ∈ S₁, x = u * a}).ncard : ZMod 2) = 0 := by
    rw [← hparity S₀ S₁ hS₀ hS₁]
    rcases hS₀_even with ⟨k, hk⟩
    rw [hk, ← two_mul]
    push_cast
    have h2z : (2 : ZMod 2) = 0 := rfl
    simp [h2z]
  rw [hncard_eq, even_iff_two_dvd]
  exact (ZMod.natCast_eq_zero_iff _ _).mp hmod2

end Thsis.Unit149

