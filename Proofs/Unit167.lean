import Statements.PutnamBench.Putnam1993A3

open PutnamBench

namespace Thsis.Unit167

private def validEquiv (n m : ℕ) [NeZero m] :
    {f : Finset (Fin n) → Fin m // ∀ A B : Finset (Fin n), f (A ∩ B) = min (f A) (f B)} ≃
    Σ k : Fin m, (Fin n → Fin ((k : ℕ) + 1)) where
  toFun f := ⟨f.1 Finset.univ, fun x => ⟨(f.1 ({x}ᶜ) : ℕ), by
    have hle : f.1 ({x}ᶜ) ≤ f.1 Finset.univ := by
      have h1 := f.2 ({x}ᶜ) Finset.univ
      rw [Finset.inter_univ] at h1
      rw [h1]
      exact min_le_right _ _
    exact Nat.lt_succ_of_le hle⟩⟩
  invFun p := ⟨fun A => Aᶜ.inf (fun x => ⟨(p.2 x : ℕ), Nat.lt_of_lt_of_le (p.2 x).isLt p.1.isLt⟩) ⊓ p.1, by
    intro A B
    dsimp only
    rw [Finset.compl_inter, Finset.inf_union]
    change min (min (Aᶜ.inf _) (Bᶜ.inf _)) p.1 = min (min (Aᶜ.inf _) p.1) (min (Bᶜ.inf _) p.1)
    simp only [min_assoc]
    congr 1
    rw [min_comm (Bᶜ.inf _), ← min_assoc, min_self]⟩
  left_inv f := by
    refine Subtype.ext (funext fun A => ?_)
    have hS : ∀ S : Finset (Fin n),
        S.inf (fun x => (⟨(f.1 ({x}ᶜ) : ℕ), (f.1 ({x}ᶜ)).isLt⟩ : Fin m)) ⊓ f.1 Finset.univ =
        f.1 Sᶜ := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | @insert x S' hx ih =>
        rw [Finset.inf_insert, Finset.compl_insert,
          show S'ᶜ.erase x = {x}ᶜ ∩ S'ᶜ by ext y; simp,
          f.2, ← ih]
        change min (min ⟨(f.1 ({x}ᶜ) : ℕ), _⟩ (S'.inf _)) (f.1 Finset.univ) =
          min (f.1 ({x}ᶜ)) (min (S'.inf _) (f.1 Finset.univ))
        rw [min_assoc]
    simpa [compl_compl] using hS Aᶜ
  right_inv p := by
    rcases p with ⟨k, g⟩
    have h1 : ((Finset.univ : Finset (Fin n))ᶜ.inf
        (fun x => (⟨(g x : ℕ), Nat.lt_of_lt_of_le (g x).isLt k.isLt⟩ : Fin m)) ⊓ k) = k := by
      simp
    refine Sigma.ext h1 (Function.hfunext rfl fun x y hxy => ?_)
    subst hxy
    refine (Fin.heq_ext_iff (congr_arg (fun t : Fin m => (t : ℕ) + 1) h1)).mpr ?_
    have hle : (⟨(g x : ℕ), Nat.lt_of_lt_of_le (g x).isLt k.isLt⟩ : Fin m) ≤ k :=
      Nat.le_of_lt_succ (g x).isLt
    change (((({x}ᶜ : Finset (Fin n))ᶜ.inf
      (fun x => (⟨(g x : ℕ), Nat.lt_of_lt_of_le (g x).isLt k.isLt⟩ : Fin m)) ⊓ k) : Fin m) : ℕ) = (g x : ℕ)
    rw [compl_compl, Finset.inf_singleton]
    change min ((⟨(g x : ℕ), Nat.lt_of_lt_of_le (g x).isLt k.isLt⟩ : Fin m) : ℕ) (k : ℕ) = (g x : ℕ)
    rw [min_eq_left (Nat.le_of_lt_succ (g x).isLt)]

/-- Unit 167: PutnamBench.putnam_1993_a3 (Putnam 1993 A3). Prove exactly this statement; do not change it. -/
theorem proof (c : ℕ → ℕ → ℕ)
(hc : ∀ n ≥ 1, ∀ m ≥ 1, c n m = {f : Finset (Fin n) → Fin m | ∀ A B : Finset (Fin n), f (A ∩ B) = min (f A) (f B)}.encard)
: ∀ n ≥ 1, ∀ m ≥ 1, c n m = ∑' j : Set.Icc 1 m, (j : ℤ) ^ n := by
  intro n hn m hm
  have : NeZero m := ⟨by omega⟩
  have hfin : {f : Finset (Fin n) → Fin m | ∀ A B : Finset (Fin n), f (A ∩ B) = min (f A) (f B)}.Finite :=
    Set.toFinite _
  have hc_enat : (c n m : ENat) = (hfin.toFinset.card : ENat) := by
    rw [hc n hn m hm, hfin.encard_eq_coe_toFinset_card]
  have hc_nat : c n m = hfin.toFinset.card := Nat.cast_injective hc_enat
  have hcard : hfin.toFinset.card = Fintype.card (Σ k : Fin m, (Fin n → Fin ((k : ℕ) + 1))) := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr ((Equiv.subtypeEquivRight (by simp)).trans (validEquiv n m))
  rw [hc_nat, hcard, Fintype.card_sigma]
  simp only [Fintype.card_fun, Fintype.card_fin]
  push_cast
  rw [tsum_fintype]
  let e : Fin m ≃ Set.Icc 1 m :=
    { toFun := fun k => ⟨(k : ℕ) + 1, by simp only [Set.mem_Icc]; omega⟩
      invFun := fun j => ⟨(j : ℕ) - 1, by have := j.2; simp only [Set.mem_Icc] at this; omega⟩
      left_inv := fun k => by ext; simp
      right_inv := fun j => by ext; have := j.2; simp only [Set.mem_Icc] at this ⊢; omega }
  exact Fintype.sum_equiv e (fun k : Fin m => ((k : ℤ) + 1) ^ n)
    (fun j : Set.Icc 1 m => (j : ℤ) ^ n) (fun k => by simp [e])

end Thsis.Unit167
