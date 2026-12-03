import Statements.PutnamBench.Putnam1970B5

open Metric Set EuclideanGeometry Filter Topology
open PutnamBench

namespace Thsis.Unit77

/-- Unit 77: PutnamBench.putnam_1970_b5 (Putnam 1970 B5). Prove exactly this statement; do not change it. -/
theorem proof (ramp : ℤ → (ℝ → ℝ))
(ramp_def : ramp = fun (n : ℤ) => (fun (x : ℝ) => if x ≤ -n then (-n : ℝ) else (if -n < x ∧ x ≤ n then x else (n : ℝ))))
(F : ℝ → ℝ)
: Continuous F ↔ (∀ n : ℕ, Continuous ((ramp n) ∘ F)) := by
  subst ramp_def
  have h_eq_max_min : ∀ n : ℕ, ∀ x : ℝ,
      (if x ≤ -(n : ℤ) then ((-(n : ℤ) : ℤ) : ℝ) else if -(n : ℤ) < x ∧ x ≤ (n : ℤ) then x else ((n : ℤ) : ℝ)) =
      max (-(n : ℝ)) (min (n : ℝ) x) := by
    intro n x
    have hn : -(n : ℝ) ≤ (n : ℝ) := by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    push_cast
    split_ifs with h1 h2
    · rw [min_eq_right (le_trans h1 hn), max_eq_left h1]
    · rw [min_eq_right h2.2, max_eq_right h2.1.le]
    · push Not at h1 h2
      have hgt : (n : ℝ) < x := h2 h1
      rw [min_eq_left hgt.le, max_eq_right hn]
  constructor
  · intro hF n
    have hramp : Continuous (fun x : ℝ => max (-(n : ℝ)) (min (n : ℝ) x)) :=
      continuous_const.max (continuous_const.min continuous_id)
    have hcomp : Continuous (fun x : ℝ => max (-(n : ℝ)) (min (n : ℝ) (F x))) := hramp.comp hF
    convert hcomp using 1
    ext x
    simpa using h_eq_max_min n (F x)
  · intro h_all
    rw [continuous_iff_continuousAt]
    intro x₀
    obtain ⟨n, hn⟩ := exists_nat_gt (|F x₀| + 1)
    have hx₀_mem : max (-(n : ℝ)) (min (n : ℝ) (F x₀)) ∈ Set.Ioo (-(n : ℝ)) (n : ℝ) := by
      have habs := abs_lt.mp (by linarith : |F x₀| < n)
      rw [min_eq_right habs.2.le, max_eq_right habs.1.le]
      exact habs
    have hcont := (h_all n).continuousAt (x := x₀)
    have hcont' : ContinuousAt (fun x : ℝ => max (-(n : ℝ)) (min (n : ℝ) (F x))) x₀ := by
      convert hcont using 1
      ext x
      simpa using (h_eq_max_min n (F x)).symm
    have h_ev : ∀ᶠ x in 𝓝 x₀, max (-(n : ℝ)) (min (n : ℝ) (F x)) ∈ Set.Ioo (-(n : ℝ)) (n : ℝ) :=
      hcont'.eventually_mem (isOpen_Ioo.mem_nhds hx₀_mem)
    have h_eq_ev : ∀ᶠ x in 𝓝 x₀, F x = max (-(n : ℝ)) (min (n : ℝ) (F x)) := by
      filter_upwards [h_ev] with x hx
      rcases hx with ⟨hlo, hhi⟩
      have h1 : -(n : ℝ) < F x := by
        by_contra hle
        push Not at hle
        have hn' : -(n : ℝ) ≤ (n : ℝ) := by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
        rw [min_eq_right (le_trans hle hn'), max_eq_left hle] at hlo
        exact lt_irrefl _ hlo
      have h2 : F x < (n : ℝ) := by
        by_contra hle
        push Not at hle
        have hn' : -(n : ℝ) ≤ (n : ℝ) := by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
        rw [min_eq_left hle, max_eq_right hn'] at hhi
        exact lt_irrefl _ hhi
      rw [min_eq_right h2.le, max_eq_right h1.le]
    exact hcont'.congr (h_eq_ev.mono (fun _ h => h.symm))

end Thsis.Unit77
