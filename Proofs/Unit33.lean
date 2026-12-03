import Statements.PutnamBench.Putnam1966A1

open PutnamBench

namespace Thsis.Unit33

private lemma four_mul_f_eq (n : ℕ) :
    4 * ∑ m ∈ Finset.Icc (0 : ℤ) n, (if Even m then m / 2 else (m - 1) / 2) =
      if Even (n : ℤ) then (n : ℤ) ^ 2 else (n : ℤ) ^ 2 - 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hsplit : Finset.Icc (0 : ℤ) ↑(k + 1) = insert (↑(k + 1) : ℤ) (Finset.Icc (0 : ℤ) k) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : (↑(k + 1) : ℤ) ∉ Finset.Icc (0 : ℤ) k := by
      simp only [Finset.mem_Icc]
      omega
    rw [hsplit, Finset.sum_insert hnot, mul_add, ih]
    rcases Int.even_or_odd (k : ℤ) with ⟨r, hr⟩ | ⟨r, hr⟩
    · have hk_even : Even (k : ℤ) := ⟨r, hr⟩
      have hk1_odd : ¬ Even (↑(k + 1) : ℤ) := by
        rintro ⟨s, hs⟩
        omega
      simp only [hk_even, ↓reduceIte, hk1_odd]
      have hdiv : ((↑(k + 1) : ℤ) - 1) / 2 = r := by omega
      rw [hdiv]
      push_cast
      linarith
    · have hk_odd : ¬ Even (k : ℤ) := by
        rintro ⟨s, hs⟩
        omega
      have hk1_even : Even (↑(k + 1) : ℤ) := ⟨r + 1, by omega⟩
      simp only [hk_odd, ↓reduceIte, hk1_even]
      have hdiv : (↑(k + 1) : ℤ) / 2 = r + 1 := by omega
      rw [hdiv]
      push_cast
      linarith

/-- Unit 33: PutnamBench.putnam_1966_a1 (Putnam 1966 A1). Prove exactly this statement; do not change it. -/
theorem proof (f : ℤ → ℤ)
(hf : f = fun n : ℤ => ∑ m ∈ Finset.Icc 0 n, (if Even m then m / 2 else (m - 1)/2))
: ∀ x y : ℤ, x > 0 ∧ y > 0 ∧ x > y → x * y = f (x + y) - f (x - y) := by
  rintro x y ⟨hx, hy, hxy⟩
  subst hf
  have h1 : 4 * ∑ m ∈ Finset.Icc 0 (x + y), (if Even m then m / 2 else (m - 1) / 2) =
      if Even (x + y) then (x + y) ^ 2 else (x + y) ^ 2 - 1 := by
    have h := four_mul_f_eq (x + y).toNat
    have heq : ((x + y).toNat : ℤ) = x + y := Int.toNat_of_nonneg (by omega)
    rwa [heq] at h
  have h2 : 4 * ∑ m ∈ Finset.Icc 0 (x - y), (if Even m then m / 2 else (m - 1) / 2) =
      if Even (x - y) then (x - y) ^ 2 else (x - y) ^ 2 - 1 := by
    have h := four_mul_f_eq (x - y).toNat
    have heq : ((x - y).toNat : ℤ) = x - y := Int.toNat_of_nonneg (by omega)
    rwa [heq] at h
  have hpar : Even (x + y) ↔ Even (x - y) := by
    constructor <;> rintro ⟨k, hk⟩
    · exact ⟨k - y, by omega⟩
    · exact ⟨k + y, by omega⟩
  by_cases he : Even (x + y)
  · have he' : Even (x - y) := hpar.mp he
    simp only [he, he', ↓reduceIte] at h1 h2
    linarith
  · have he' : ¬ Even (x - y) := fun h => he (hpar.mpr h)
    simp only [he, he', ↓reduceIte] at h1 h2
    linarith

end Thsis.Unit33

