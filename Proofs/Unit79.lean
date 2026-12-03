import Statements.PutnamBench.Putnam1971A1

open Set
open PutnamBench

namespace Thsis.Unit79

/-- Unit 79: PutnamBench.putnam_1971_a1 (Putnam 1971 A1). Prove exactly this statement; do not change it. -/
theorem proof (S : Set (ℤ × ℤ × ℤ))
(hS : S.ncard = 9)
(L : (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) → Set (ℝ × ℝ × ℝ))
(hL : L = fun ((a, b, c), (d, e, f)) =>
{(t*a + (1-t)*d, t*b + (1-t)*e, t*c + (1-t)*f) | t ∈ Ioo (0 : ℝ) 1})
: ∃ x y z : ℤ, ∃ P Q : ℤ × ℤ × ℤ, P ∈ S ∧ Q ∈ S ∧ P ≠ Q ∧ ((x : ℝ), (y : ℝ), (z : ℝ)) ∈ L (P, Q) := by
  have hS_fin : S.Finite := Set.finite_of_ncard_ne_zero (by omega)
  let Sfin : Finset (ℤ × ℤ × ℤ) := hS_fin.toFinset
  have hSfin_card : Sfin.card = 9 := by
    rw [← Set.ncard_coe_finset, hS_fin.coe_toFinset, hS]
  let f : ℤ × ℤ × ℤ → Bool × Bool × Bool :=
    fun (a, b, c) => (decide (a % 2 = 0), decide (b % 2 = 0), decide (c % 2 = 0))
  have hlt : (Finset.univ : Finset (Bool × Bool × Bool)).card < Sfin.card := by
    rw [hSfin_card]
    decide
  obtain ⟨P, hP, Q, hQ, hne, hfeq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to (f := f) hlt (fun _ _ => Finset.mem_univ _)
  have hPS : P ∈ S := hS_fin.mem_toFinset.mp hP
  have hQS : Q ∈ S := hS_fin.mem_toFinset.mp hQ
  rcases P with ⟨a, b, c⟩
  rcases Q with ⟨d, e, g⟩
  have ha_eq : decide (a % 2 = 0) = decide (d % 2 = 0) := congrArg Prod.fst hfeq
  have hb_eq : decide (b % 2 = 0) = decide (e % 2 = 0) := congrArg (Prod.fst ∘ Prod.snd) hfeq
  have hc_eq : decide (c % 2 = 0) = decide (g % 2 = 0) := congrArg (Prod.snd ∘ Prod.snd) hfeq
  rw [decide_eq_decide] at ha_eq hb_eq hc_eq
  have ha : (a + d) % 2 = 0 := by omega
  have hb : (b + e) % 2 = 0 := by omega
  have hc : (c + g) % 2 = 0 := by omega
  refine ⟨(a + d) / 2, (b + e) / 2, (c + g) / 2, (a, b, c), (d, e, g), hPS, hQS, hne, ?_⟩
  subst hL
  refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
  have hax : ((a + d) / 2 : ℤ) * 2 = a + d := by omega
  have hby : ((b + e) / 2 : ℤ) * 2 = b + e := by omega
  have hcz : ((c + g) / 2 : ℤ) * 2 = c + g := by omega
  have hax' : (((a + d) / 2 : ℤ) : ℝ) * 2 = (a : ℝ) + d := by exact_mod_cast hax
  have hby' : (((b + e) / 2 : ℤ) : ℝ) * 2 = (b : ℝ) + e := by exact_mod_cast hby
  have hcz' : (((c + g) / 2 : ℤ) : ℝ) * 2 = (c : ℝ) + g := by exact_mod_cast hcz
  ext <;> dsimp only <;> linarith

end Thsis.Unit79
