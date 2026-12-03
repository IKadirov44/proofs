import Statements.PutnamBench.Putnam1977B6

open RingHom Set Nat Filter Topology
open PutnamBench

namespace Thsis.Unit115

/-- Unit 115: PutnamBench.putnam_1977_b6 (Putnam 1977 B6). Prove exactly this statement; do not change it. -/
theorem proof {G : Type*}
[Group G]
(H : Subgroup G)
[Finite H]
(h : ℕ)
(h_def : h = Nat.card H)
(a : G)
(ha : ∀ x : H, (x*a)^3 = 1)
(P : Set G)
(hP : P = {g : G | ∃ xs : List H, (xs.length ≥ 1) ∧ g = (List.map (fun h : H => h*a) xs).prod})
: (Finite P) ∧ (P.ncard ≤ 3*h^2) := by
  let S1 : Set G := Set.range (fun p : H × H => (p.1 : G) * a * (p.2 : G))
  let S2 : Set G := Set.range (fun p : H × H => (p.1 : G) * a * (p.2 : G) * a)
  let S3 : Set G := Set.range (fun p : H × H => (p.1 : G) * a ^ 2 * (p.2 : G) * a)
  let S : Set G := S1 ∪ S2 ∪ S3
  have ha3 : a ^ 3 = 1 := by
    simpa using ha 1
  have ha_inv : a⁻¹ = a ^ 2 := by
    calc a⁻¹ = a⁻¹ * a ^ 3 := by rw [ha3, mul_one]
      _ = a⁻¹ * (a * a ^ 2) := by rw [_root_.pow_succ']
      _ = (a⁻¹ * a) * a ^ 2 := by rw [mul_assoc]
      _ = a ^ 2 := by rw [inv_mul_cancel, one_mul]
  have h_axa : ∀ x : H, a * (x : G) * a = (x⁻¹ : H) * a ^ 2 * (x⁻¹ : H) := by
    intro x
    have hx := ha x
    have hx' : (x : G) * a * (x : G) * a * (x : G) * a = 1 := by
      simpa only [pow_three, mul_assoc] using hx
    calc a * (x : G) * a
        = (x : G)⁻¹ * ((x : G) * a * (x : G) * a * (x : G) * a) * (a⁻¹ * (x : G)⁻¹) := by
          group
      _ = (x : G)⁻¹ * 1 * (a⁻¹ * (x : G)⁻¹) := by rw [hx']
      _ = (x⁻¹ : H) * a ^ 2 * (x⁻¹ : H) := by
          simp [ha_inv, mul_assoc]
  have h_a2wa2 : ∀ w : H, a ^ 2 * (w : G) * a ^ 2 = (w⁻¹ : H) * a * (w⁻¹ : H) := by
    intro w
    have hw := ha (w⁻¹)
    have hw_inv : a⁻¹ * (w : G) * a⁻¹ * (w : G) * a⁻¹ * (w : G) = 1 := by
      have h1 : (((w⁻¹ : H) : G) * a) ^ 3 = 1 := hw
      have h2 : ((((w⁻¹ : H) : G) * a) ^ 3)⁻¹ = 1 := by rw [h1, inv_one]
      simpa only [pow_three, mul_inv_rev, inv_inv, Subgroup.coe_inv, mul_assoc] using h2
    calc a ^ 2 * (w : G) * a ^ 2
        = a⁻¹ * (w : G) * a⁻¹ := by rw [ha_inv]
      _ = (a⁻¹ * (w : G) * a⁻¹ * (w : G) * a⁻¹ * (w : G)) * ((w : G)⁻¹ * a * (w : G)⁻¹) := by
          group
      _ = 1 * ((w : G)⁻¹ * a * (w : G)⁻¹) := by rw [hw_inv]
      _ = (w⁻¹ : H) * a * (w⁻¹ : H) := by simp [mul_assoc]
  have h_step : ∀ g ∈ S, ∀ z : H, g * ((z : G) * a) ∈ S := by
    intro g hg z
    rcases hg with (⟨⟨x, y⟩, rfl⟩ | ⟨⟨x, y⟩, rfl⟩) | ⟨⟨x, y⟩, rfl⟩
    · left; right
      refine ⟨(x, y * z), ?_⟩
      simp [mul_assoc]
    · right
      refine ⟨(x * y⁻¹, y⁻¹ * z), ?_⟩
      have h_eq : (x : G) * a * (y : G) * a * ((z : G) * a) =
          (x : G) * (a * (y : G) * a) * (z : G) * a := by group
      rw [h_eq, h_axa y]
      simp [mul_assoc]
    · left; left
      let w : H := y * z⁻¹
      refine ⟨(x * w⁻¹, w⁻¹ * z⁻¹), ?_⟩
      have h_eq : (x : G) * a ^ 2 * (y : G) * a * ((z : G) * a) =
          (x : G) * a ^ 2 * (y : G) * (a * (z : G) * a) := by group
      rw [h_eq, h_axa z]
      have h_eq2 : (x : G) * a ^ 2 * (y : G) * ((z⁻¹ : H) * a ^ 2 * (z⁻¹ : H)) =
          (x : G) * (a ^ 2 * (w : G) * a ^ 2) * ((z⁻¹ : H) : G) := by
        simp only [w, Subgroup.coe_mul, Subgroup.coe_inv]
        group
      rw [h_eq2, h_a2wa2 w]
      simp [mul_assoc]
  have h_sub : P ⊆ S := by
    intro g hg
    rw [hP] at hg
    rcases hg with ⟨xs, hlen, rfl⟩
    cases xs with
    | nil => simp at hlen
    | cons x xs' =>
      induction xs' using List.reverseRecOn with
      | nil =>
        left; left
        refine ⟨(x, 1), ?_⟩
        simp
      | append_singleton rest z ih =>
        rw [← List.cons_append, List.map_append, List.prod_append, List.map_singleton,
          List.prod_singleton]
        exact h_step _ (ih (by simp)) z
  have hS1_fin : S1.Finite := Set.finite_range _
  have hS2_fin : S2.Finite := Set.finite_range _
  have hS3_fin : S3.Finite := Set.finite_range _
  have hS_fin : S.Finite := (hS1_fin.union hS2_fin).union hS3_fin
  have hP_fin : P.Finite := hS_fin.subset h_sub
  refine ⟨hP_fin.to_subtype, ?_⟩
  have h_ncard_range : ∀ f : H × H → G, (Set.range f).ncard ≤ h ^ 2 := fun f => by
    rw [← Set.image_univ]
    calc (f '' Set.univ).ncard ≤ (Set.univ : Set (H × H)).ncard :=
          Set.ncard_image_le (Set.toFinite _)
      _ = Nat.card (H × H) := Set.ncard_univ (H × H)
      _ = Nat.card H * Nat.card H := Nat.card_prod H H
      _ = h ^ 2 := by rw [← h_def]; ring
  have h_ncard_S1 : S1.ncard ≤ h ^ 2 := h_ncard_range _
  have h_ncard_S2 : S2.ncard ≤ h ^ 2 := h_ncard_range _
  have h_ncard_S3 : S3.ncard ≤ h ^ 2 := h_ncard_range _
  calc P.ncard ≤ S.ncard := Set.ncard_le_ncard h_sub hS_fin
    _ ≤ (S1 ∪ S2).ncard + S3.ncard := Set.ncard_union_le _ _
    _ ≤ S1.ncard + S2.ncard + S3.ncard := _root_.add_le_add (Set.ncard_union_le _ _) le_rfl
    _ ≤ h ^ 2 + h ^ 2 + h ^ 2 := by linarith
    _ = 3 * h ^ 2 := by ring

end Thsis.Unit115

