import Statements.PutnamBench.Putnam1987B3

open MvPolynomial Real Nat
open PutnamBench

namespace Thsis.Unit147

/-- Unit 147: PutnamBench.putnam_1987_b3 (Putnam 1987 B3). Prove exactly this statement; do not change it. -/
theorem proof (F : Type*) [Field F]
(hF : (1 : F) + 1 ≠ 0)
: {(x, y) : F × F | x ^ 2 + y ^ 2 = 1} = {(1, 0)} ∪ {((r ^ 2 - 1) / (r ^ 2 + 1), (2 * r) / (r ^ 2 + 1)) | r ∈ {r' : F | r' ^ 2 ≠ -1}} := by
  ext ⟨x, y⟩
  simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq, Prod.mk.injEq]
  constructor
  · intro hxy
    by_cases hx : x = 1
    · left
      have hy2 : y ^ 2 = 0 := by
        rw [hx] at hxy
        linear_combination hxy
      exact ⟨hx, sq_eq_zero_iff.mp hy2⟩
    · right
      have h1x : (1 : F) - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
      have h2 : (2 : F) ≠ 0 := by rw [← one_add_one_eq_two]; exact hF
      have hr2 : (y / (1 - x)) ^ 2 + 1 = 2 / (1 - x) := by
        field_simp [h1x]
        linear_combination hxy
      refine ⟨y / (1 - x), ?_, ?_⟩
      · intro hr
        have hr1 : (y / (1 - x)) ^ 2 + 1 = 0 := by
          rw [hr]
          ring
        rw [hr2] at hr1
        exact div_ne_zero h2 h1x hr1
      · rw [hr2]
        constructor
        · field_simp [h1x, h2]
          linear_combination hxy
        · field_simp [h1x, h2]
  · rintro (⟨rfl, rfl⟩ | ⟨r, hr, rfl, rfl⟩)
    · norm_num
    · have hr1 : r ^ 2 + 1 ≠ 0 := by
        intro h
        apply hr
        linear_combination h
      field_simp [hr1]
      ring

end Thsis.Unit147

