import Statements.PutnamBench.Putnam1979A5

open Set
open PutnamBench

namespace Thsis.Unit124

private lemma exists_cubic_roots :
    ∃ α β γ : ℝ, α ∈ Ioo 1 2 ∧ β ∈ Ioo 2 3 ∧ γ ∈ Ioo 5 6 ∧
      α ^ 3 - 10 * α ^ 2 + 29 * α - 25 = 0 ∧
      β ^ 3 - 10 * β ^ 2 + 29 * β - 25 = 0 ∧
      γ ^ 3 - 10 * γ ^ 2 + 29 * γ - 25 = 0 := by
  let f : ℝ → ℝ := fun x => x ^ 3 - 10 * x ^ 2 + 29 * x - 25
  have hcont : Continuous f := by fun_prop
  have hf1 : f 1 = -5 := by dsimp [f]; norm_num
  have hf2 : f 2 = 1 := by dsimp [f]; norm_num
  have hf3 : f 3 = -1 := by dsimp [f]; norm_num
  have hf5 : f 5 = -5 := by dsimp [f]; norm_num
  have hf6 : f 6 = 5 := by dsimp [f]; norm_num
  have h12 : (0 : ℝ) ∈ f '' Ioo 1 2 :=
    intermediate_value_Ioo (by norm_num : (1 : ℝ) ≤ 2) hcont.continuousOn ⟨by linarith, by linarith⟩
  have h23 : (0 : ℝ) ∈ f '' Ioo 2 3 :=
    intermediate_value_Ioo' (by norm_num : (2 : ℝ) ≤ 3) hcont.continuousOn ⟨by linarith, by linarith⟩
  have h56 : (0 : ℝ) ∈ f '' Ioo 5 6 :=
    intermediate_value_Ioo (by norm_num : (5 : ℝ) ≤ 6) hcont.continuousOn ⟨by linarith, by linarith⟩
  obtain ⟨α, hα_mem, hα_eq⟩ := h12
  obtain ⟨β, hβ_mem, hβ_eq⟩ := h23
  obtain ⟨γ, hγ_mem, hγ_eq⟩ := h56
  exact ⟨α, β, γ, hα_mem, hβ_mem, hγ_mem, hα_eq, hβ_eq, hγ_eq⟩

private lemma vieta_recip_sum {α β γ : ℝ}
    (hα_pos : 0 < α) (hβ_pos : 0 < β) (hγ_pos : 0 < γ)
    (hαβ : α ≠ β) (hαγ : α ≠ γ) (hβγ : β ≠ γ)
    (hα : α ^ 3 - 10 * α ^ 2 + 29 * α - 25 = 0)
    (hβ : β ^ 3 - 10 * β ^ 2 + 29 * β - 25 = 0)
    (hγ : γ ^ 3 - 10 * γ ^ 2 + 29 * γ - 25 = 0) :
    1 / α + 1 / β + 1 / γ = 29 / 25 := by
  let A : ℝ := (α + β + γ) - 10
  let B : ℝ := 29 - (α * β + α * γ + β * γ)
  let C : ℝ := α * β * γ - 25
  have hq : ∀ x : ℝ, x ^ 3 - 10 * x ^ 2 + 29 * x - 25 = 0 →
      (x - α) * (x - β) * (x - γ) = 0 →
      A * x ^ 2 + B * x + C = 0 := by
    intro x hx1 hx2
    dsimp only [A, B, C]
    linear_combination hx1 - hx2
  have eα : A * α ^ 2 + B * α + C = 0 := hq α hα (by ring)
  have eβ : A * β ^ 2 + B * β + C = 0 := hq β hβ (by ring)
  have eγ : A * γ ^ 2 + B * γ + C = 0 := hq γ hγ (by ring)
  have hA : A = 0 := by
    by_contra hAne
    have d12 : (α - β) * (A * (α + β) + B) = 0 := by linear_combination eα - eβ
    have d13 : (α - γ) * (A * (α + γ) + B) = 0 := by linear_combination eα - eγ
    have f12 : A * (α + β) + B = 0 := (mul_eq_zero.mp d12).resolve_left (sub_ne_zero.mpr hαβ)
    have f13 : A * (α + γ) + B = 0 := (mul_eq_zero.mp d13).resolve_left (sub_ne_zero.mpr hαγ)
    have f23 : A * (β - γ) = 0 := by linear_combination f12 - f13
    exact hβγ (sub_eq_zero.mp ((mul_eq_zero.mp f23).resolve_left hAne))
  have hB : B = 0 := by
    have d12 : B * (α - β) = 0 := by linear_combination eα - eβ - (α ^ 2 - β ^ 2) * hA
    exact (mul_eq_zero.mp d12).resolve_right (sub_ne_zero.mpr hαβ)
  have hC : C = 0 := by linear_combination eα - α ^ 2 * hA - α * hB
  dsimp only [B, C] at hB hC
  field_simp [hα_pos.ne', hβ_pos.ne', hγ_pos.ne']
  linear_combination -25 * hB - 29 * hC

private lemma beatty_finset_card (x : ℝ) (hx : 1 < x) (n M : ℕ) :
    ∃ A : Finset ℤ, A ⊆ Finset.Ioc (n : ℤ) (M : ℤ) ∧
      (∀ m ∈ A, ∃ c : ℕ, Int.floor ((c : ℝ) * x) = m) ∧
      ((M : ℝ) / x - ((n : ℝ) + 1) / x - 1 ≤ (A.card : ℝ)) := by
  let c_min : ℕ := Nat.floor (((n : ℝ) + 1) / x) + 1
  let c_max : ℕ := Nat.floor ((M : ℝ) / x)
  let f : ℕ → ℤ := fun c => Int.floor ((c : ℝ) * x)
  let A : Finset ℤ := (Finset.Icc c_min c_max).image f
  refine ⟨A, ?_, ?_, ?_⟩
  · intro m hm
    rcases Finset.mem_image.mp hm with ⟨c, hc, rfl⟩
    rw [Finset.mem_Icc] at hc
    rw [Finset.mem_Ioc]
    have hx_pos : 0 < x := by linarith
    have hc_min : ((n : ℝ) + 1) / x < (c_min : ℝ) := by
      dsimp only [c_min]
      push_cast
      exact Nat.lt_floor_add_one _
    have hc_lo : ((n : ℝ) + 1) / x < (c : ℝ) := by
      have : (c_min : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc.1
      linarith
    have hmul_lo : (n : ℝ) + 1 < (c : ℝ) * x := (div_lt_iff₀ hx_pos).mp hc_lo
    have hc_max : (c_max : ℝ) ≤ (M : ℝ) / x := Nat.floor_le (by positivity)
    have hc_hi : (c : ℝ) ≤ (M : ℝ) / x := by
      have : (c : ℝ) ≤ (c_max : ℝ) := by exact_mod_cast hc.2
      linarith
    have hmul_hi : (c : ℝ) * x ≤ (M : ℝ) := (le_div_iff₀ hx_pos).mp hc_hi
    constructor
    · have : ((n : ℤ) + 1 : ℤ) ≤ f c := Int.le_floor.mpr (by push_cast; linarith)
      omega
    · exact Int.floor_le_iff.mpr (by push_cast; linarith)
  · intro m hm
    rcases Finset.mem_image.mp hm with ⟨c, _, rfl⟩
    exact ⟨c, rfl⟩
  · have hinj : Function.Injective f := by
      intro c₁ c₂ heq
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have hle : (c₁ : ℝ) + 1 ≤ (c₂ : ℝ) := by exact_mod_cast hlt
        have hmul : (c₁ : ℝ) * x + 1 < (c₂ : ℝ) * x := by nlinarith
        have hfl : f c₁ + 1 ≤ f c₂ := by
          apply Int.le_floor.mpr
          push_cast
          have : (f c₁ : ℝ) ≤ (c₁ : ℝ) * x := Int.floor_le _
          linarith
        omega
      · have hle : (c₂ : ℝ) + 1 ≤ (c₁ : ℝ) := by exact_mod_cast hlt
        have hmul : (c₂ : ℝ) * x + 1 < (c₁ : ℝ) * x := by nlinarith
        have hfl : f c₂ + 1 ≤ f c₁ := by
          apply Int.le_floor.mpr
          push_cast
          have : (f c₂ : ℝ) ≤ (c₂ : ℝ) * x := Int.floor_le _
          linarith
        omega
    have hcard : A.card = (Finset.Icc c_min c_max).card := Finset.card_image_of_injective _ hinj
    rw [hcard, Nat.card_Icc]
    have h1 : (M : ℝ) / x - 1 < (c_max : ℝ) := by
      dsimp only [c_max]
      linarith [Nat.lt_floor_add_one ((M : ℝ) / x)]
    have h2 : (c_min : ℝ) ≤ ((n : ℝ) + 1) / x + 1 := by
      dsimp only [c_min]
      push_cast
      linarith [Nat.floor_le (by positivity : 0 ≤ ((n : ℝ) + 1) / x)]
    have h3 : (c_max : ℝ) + 1 - (c_min : ℝ) ≤ ((c_max + 1 - c_min : ℕ) : ℝ) := by
      by_cases hle : c_min ≤ c_max + 1
      · have hcast : ((c_max + 1 - c_min : ℕ) : ℝ) = (c_max : ℝ) + 1 - (c_min : ℝ) := by
          have : c_max + 1 - c_min + c_min = c_max + 1 := by omega
          have : ((c_max + 1 - c_min : ℕ) : ℝ) + (c_min : ℝ) = (c_max : ℝ) + 1 := by exact_mod_cast this
          linarith
        linarith
      · have h0 : c_max + 1 - c_min = 0 := by omega
        rw [h0]
        have : (c_max : ℝ) + 1 < (c_min : ℝ) := by exact_mod_cast (by omega : c_max + 1 < c_min)
        linarith
    linarith

/-- Unit 124: PutnamBench.putnam_1979_a5 (Putnam 1979 A5). Prove exactly this statement; do not change it. -/
theorem proof (S : ℝ → ℕ → ℤ)
(hS : S = fun x : ℝ => fun n : ℕ => Int.floor (n*x))
(P : ℝ → Prop)
(hP : ∀ x, P x ↔ x^3 - 10*x^2 + 29*x - 25 = 0)
: ∃ α β : ℝ, α ≠ β ∧ P α ∧ P β ∧ ∀ n : ℕ, ∃ m : ℤ, m > n ∧ ∃ c d : ℕ, S α c = m ∧ S β d = m := by
  obtain ⟨α, β, γ, hα_mem, hβ_mem, hγ_mem, hα_rt, hβ_rt, hγ_rt⟩ := exists_cubic_roots
  have hαβ : α ≠ β := by linarith [hα_mem.2, hβ_mem.1]
  have hαγ : α ≠ γ := by linarith [hα_mem.2, hγ_mem.1]
  have hβγ : β ≠ γ := by linarith [hβ_mem.2, hγ_mem.1]
  have hrecip : 1 / α + 1 / β + 1 / γ = 29 / 25 :=
    vieta_recip_sum (by linarith [hα_mem.1]) (by linarith [hβ_mem.1]) (by linarith [hγ_mem.1])
      hαβ hαγ hβγ hα_rt hβ_rt hγ_rt
  let Q : ℝ → ℝ → Prop := fun x y => ∀ n : ℕ, ∃ m : ℤ, m > n ∧ ∃ c d : ℕ, S x c = m ∧ S y d = m
  have hstep : ∀ n : ℕ, (∃ m : ℤ, m > n ∧ ∃ c d : ℕ, S α c = m ∧ S β d = m) ∨
      (∃ m : ℤ, m > n ∧ ∃ c d : ℕ, S α c = m ∧ S γ d = m) ∨
      (∃ m : ℤ, m > n ∧ ∃ c d : ℕ, S β c = m ∧ S γ d = m) := by
    intro n
    let M : ℕ := 25 * (n + 100)
    have hnM : n ≤ M := by dsimp [M]; omega
    obtain ⟨Aα, hAα_sub, hAα_mem, hAα_card⟩ := beatty_finset_card α hα_mem.1 n M
    obtain ⟨Aβ, hAβ_sub, hAβ_mem, hAβ_card⟩ := beatty_finset_card β (by linarith [hβ_mem.1]) n M
    obtain ⟨Aγ, hAγ_sub, hAγ_mem, hAγ_card⟩ := beatty_finset_card γ (by linarith [hγ_mem.1]) n M
    have hsum_gt : (M : ℝ) - (n : ℝ) < (Aα.card : ℝ) + (Aβ.card : ℝ) + (Aγ.card : ℝ) := by
      have hM_real : (M : ℝ) = 25 * ((n : ℝ) + 100) := by dsimp [M]; push_cast; ring
      have hcalc : ((M : ℝ) / α - ((n : ℝ) + 1) / α - 1) +
          ((M : ℝ) / β - ((n : ℝ) + 1) / β - 1) +
          ((M : ℝ) / γ - ((n : ℝ) + 1) / γ - 1) =
          ((M : ℝ) - ((n : ℝ) + 1)) * (1 / α + 1 / β + 1 / γ) - 3 := by ring
      rw [hrecip] at hcalc
      linarith
    have hIoc_card : ((Finset.Ioc (n : ℤ) (M : ℤ)).card : ℝ) = (M : ℝ) - (n : ℝ) := by
      rw [Int.card_Ioc]
      have hsub : ((M : ℤ) - (n : ℤ)).toNat = M - n := by omega
      rw [hsub]
      have : (M - n : ℕ) + n = M := by omega
      have : ((M - n : ℕ) : ℝ) + (n : ℝ) = (M : ℝ) := by exact_mod_cast this
      linarith
    have hnot_disj : ¬ (Disjoint Aα Aβ ∧ Disjoint Aα Aγ ∧ Disjoint Aβ Aγ) := by
      rintro ⟨hd1, hd2, hd3⟩
      have hunion_sub : Aα ∪ Aβ ∪ Aγ ⊆ Finset.Ioc (n : ℤ) (M : ℤ) :=
        Finset.union_subset (Finset.union_subset hAα_sub hAβ_sub) hAγ_sub
      have hunion_card : (Aα ∪ Aβ ∪ Aγ).card ≤ (Finset.Ioc (n : ℤ) (M : ℤ)).card :=
        Finset.card_le_card hunion_sub
      have hd12 : Disjoint (Aα ∪ Aβ) Aγ := Finset.disjoint_union_left.mpr ⟨hd2, hd3⟩
      rw [Finset.card_union_of_disjoint hd12, Finset.card_union_of_disjoint hd1] at hunion_card
      have hunion_real : ((Aα.card + Aβ.card + Aγ.card : ℕ) : ℝ) ≤ ((Finset.Ioc (n : ℤ) (M : ℤ)).card : ℝ) := by
        exact_mod_cast hunion_card
      push_cast at hunion_real
      linarith
    rw [hS]
    by_cases hd1 : Disjoint Aα Aβ
    · by_cases hd2 : Disjoint Aα Aγ
      · have hd3 : ¬ Disjoint Aβ Aγ := fun h => hnot_disj ⟨hd1, hd2, h⟩
        rw [Finset.not_disjoint_iff] at hd3
        obtain ⟨m, hmβ, hmγ⟩ := hd3
        have hm_gt : m > (n : ℤ) := (Finset.mem_Ioc.mp (hAβ_sub hmβ)).1
        obtain ⟨c, hc⟩ := hAβ_mem m hmβ
        obtain ⟨d, hd⟩ := hAγ_mem m hmγ
        right; right; exact ⟨m, hm_gt, c, d, hc, hd⟩
      · rw [Finset.not_disjoint_iff] at hd2
        obtain ⟨m, hmα, hmγ⟩ := hd2
        have hm_gt : m > (n : ℤ) := (Finset.mem_Ioc.mp (hAα_sub hmα)).1
        obtain ⟨c, hc⟩ := hAα_mem m hmα
        obtain ⟨d, hd⟩ := hAγ_mem m hmγ
        right; left; exact ⟨m, hm_gt, c, d, hc, hd⟩
    · rw [Finset.not_disjoint_iff] at hd1
      obtain ⟨m, hmα, hmβ⟩ := hd1
      have hm_gt : m > (n : ℤ) := (Finset.mem_Ioc.mp (hAα_sub hmα)).1
      obtain ⟨c, hc⟩ := hAα_mem m hmα
      obtain ⟨d, hd⟩ := hAβ_mem m hmβ
      left; exact ⟨m, hm_gt, c, d, hc, hd⟩
  have hQ_or : Q α β ∨ Q α γ ∨ Q β γ := by
    by_contra h
    dsimp only [Q] at h
    push Not at h
    rcases h with ⟨⟨n1, hn1⟩, ⟨n2, hn2⟩, ⟨n3, hn3⟩⟩
    let N := max n1 (max n2 n3)
    rcases hstep N with ⟨m, hm, c, d, hc, hd⟩ | ⟨m, hm, c, d, hc, hd⟩ | ⟨m, hm, c, d, hc, hd⟩
    · exact hn1 m (lt_of_le_of_lt (by exact_mod_cast le_max_left n1 (max n2 n3)) hm) c d hc hd
    · exact hn2 m (lt_of_le_of_lt (by exact_mod_cast (le_trans (le_max_left n2 n3) (le_max_right n1 _))) hm) c d hc hd
    · exact hn3 m (lt_of_le_of_lt (by exact_mod_cast (le_trans (le_max_right n2 n3) (le_max_right n1 _))) hm) c d hc hd
  rcases hQ_or with hQ | hQ | hQ
  · exact ⟨α, β, hαβ, (hP α).mpr hα_rt, (hP β).mpr hβ_rt, hQ⟩
  · exact ⟨α, γ, hαγ, (hP α).mpr hα_rt, (hP γ).mpr hγ_rt, hQ⟩
  · exact ⟨β, γ, hβγ, (hP β).mpr hβ_rt, (hP γ).mpr hγ_rt, hQ⟩

end Thsis.Unit124
