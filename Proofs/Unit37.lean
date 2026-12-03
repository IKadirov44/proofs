import Statements.PutnamBench.Putnam1966A5

open Topology Filter
open PutnamBench

namespace Thsis.Unit37

/-- Unit 37: PutnamBench.putnam_1966_a5 (Putnam 1966 A5). Prove exactly this statement; do not change it. -/
theorem proof (C : Set (ℝ → ℝ))
(hC : C = {f : ℝ → ℝ | Continuous f})
(T : (ℝ → ℝ) → (ℝ → ℝ))
(imageTC : ∀ f ∈ C, T f ∈ C)
(linearT : ∀ a b : ℝ, ∀ f ∈ C, ∀ g ∈ C, T ((fun x => a)*f + (fun x => b)*g) = (fun x => a)*(T f) + (fun x => b)*(T g))
(localT : ∀ r s : ℝ, r ≤ s → ∀ f ∈ C, ∀ g ∈ C, (∀ x ∈ Set.Icc r s, f x = g x) → (∀ x ∈ Set.Icc r s, T f x = T g x))
: ∃ f ∈ C, ∀ g ∈ C, T g = f * g := by
  have h1C : (fun _ : ℝ => (1 : ℝ)) ∈ C := by
    rw [hC]
    exact continuous_const
  have h0C : (fun _ : ℝ => (0 : ℝ)) ∈ C := by
    rw [hC]
    exact continuous_const
  have hT0 : T (fun _ => 0) = fun _ => 0 := by
    have h := linearT 0 0 (fun _ => 0) h0C (fun _ => 0) h0C
    have hzero : (fun _ : ℝ => (0 : ℝ)) * (fun _ => 0) + (fun _ => 0) * (fun _ => 0) = fun _ => 0 := by
      ext x; simp only [Pi.add_apply, Pi.mul_apply, mul_zero, add_zero]
    rw [hzero] at h
    rw [h]
    ext x
    simp
  refine ⟨T (fun _ => 1), imageTC _ h1C, ?_⟩
  intro g hgC
  ext x₀
  have hzero_at : ∀ h ∈ C, h x₀ = 0 → T h x₀ = 0 := by
    intro h hhC hh0
    let h₁ : ℝ → ℝ := fun x => if x ∈ Set.Iic x₀ then 0 else h x
    let h₂ : ℝ → ℝ := fun x => if x ∈ Set.Ici x₀ then 0 else h x
    have hh_cont : Continuous h := by rwa [hC] at hhC
    have hh₁C : h₁ ∈ C := by
      rw [hC]
      refine continuous_const.if ?_ hh_cont
      intro a ha
      rw [Set.setOf_mem_eq, frontier_Iic] at ha
      rw [ha, hh0]
    have hh₂C : h₂ ∈ C := by
      rw [hC]
      refine continuous_const.if ?_ hh_cont
      intro a ha
      rw [Set.setOf_mem_eq, frontier_Ici] at ha
      rw [ha, hh0]
    have hsplit : (fun _ : ℝ => (1 : ℝ)) * h₁ + (fun _ : ℝ => (1 : ℝ)) * h₂ = h := by
      ext x
      dsimp [h₁, h₂]
      rcases lt_trichotomy x x₀ with hlt | rfl | hgt
      · have h1 : x ∈ Set.Iic x₀ := hlt.le
        have h2 : x ∉ Set.Ici x₀ := not_le.mpr hlt
        simp [h1, h2]
      · simp [hh0]
      · have h1 : x ∉ Set.Iic x₀ := not_le.mpr hgt
        have h2 : x ∈ Set.Ici x₀ := hgt.le
        simp [h1, h2]
    have hT1 : T h₁ x₀ = 0 := by
      have hloc := localT (x₀ - 1) x₀ (by linarith) h₁ hh₁C (fun _ => 0) h0C ?_ x₀
        ⟨by linarith, le_rfl⟩
      · rw [hT0] at hloc
        exact hloc
      · intro x hx
        dsimp [h₁]
        simp [hx.2]
    have hT2 : T h₂ x₀ = 0 := by
      have hloc := localT x₀ (x₀ + 1) (by linarith) h₂ hh₂C (fun _ => 0) h0C ?_ x₀
        ⟨le_rfl, by linarith⟩
      · rw [hT0] at hloc
        exact hloc
      · intro x hx
        dsimp [h₂]
        simp [hx.1]
    have hlin := linearT 1 1 h₁ hh₁C h₂ hh₂C
    rw [hsplit] at hlin
    have hx₀ := congr_fun hlin x₀
    simp only [Pi.add_apply, Pi.mul_apply, one_mul] at hx₀
    rw [hx₀, hT1, hT2, add_zero]
  let h : ℝ → ℝ := (fun _ => 1) * g + (fun _ => -g x₀) * (fun _ => 1)
  have hhC : h ∈ C := by
    rw [hC]
    have hg_cont : Continuous g := by rwa [hC] at hgC
    exact (continuous_const.mul hg_cont).add (continuous_const.mul continuous_const)
  have hh0 : h x₀ = 0 := by
    dsimp [h]
    ring
  have hTh0 := hzero_at h hhC hh0
  have hlin := linearT 1 (-g x₀) g hgC (fun _ => 1) h1C
  have hlin_x := congr_fun hlin x₀
  change T h x₀ = _ at hlin_x
  rw [hTh0] at hlin_x
  simp only [Pi.add_apply, Pi.mul_apply, one_mul] at hlin_x
  change T g x₀ = T (fun _ => 1) x₀ * g x₀
  linarith

end Thsis.Unit37
