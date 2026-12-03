import Statements.PutnamBench.Putnam1962A1

open MeasureTheory
open PutnamBench

namespace Thsis.Unit1

private def orient (p q r : ℝ × ℝ) : ℝ :=
  (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)

private lemma orient_self_left (p q : ℝ × ℝ) : orient p q p = 0 := by
  unfold orient; ring

private lemma orient_self_right (p q : ℝ × ℝ) : orient p q q = 0 := by
  unfold orient; ring

private lemma orient_cyclic (a b c : ℝ × ℝ) : orient b c a = orient a b c := by
  unfold orient; ring

private lemma orient_combo3 (p q a b c : ℝ × ℝ) (u v w : ℝ) (hsum : u + v + w = 1) :
    orient p q (u • a + v • b + w • c) =
      u * orient p q a + v * orient p q b + w * orient p q c := by
  unfold orient
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  linear_combination (q.1 * p.2 - p.1 * q.2) * hsum

private lemma orient_combo2 (p q x y : ℝ × ℝ) (u v : ℝ) (hsum : u + v = 1) :
    orient p q (u • x + v • y) = u * orient p q x + v * orient p q y := by
  have h := orient_combo3 p q x y 0 u v 0 (by linarith)
  simpa using h

private lemma convex_orient_mul_lt (p q : ℝ × ℝ) (s M : ℝ) :
    Convex ℝ {x : ℝ × ℝ | orient p q x * s < M} := by
  intro x hx y hy a b ha hb hab
  change orient p q (a • x + b • y) * s < M
  rw [orient_combo2 p q x y a b hab]
  have hx' : orient p q x * s < M := hx
  have hy' : orient p q y * s < M := hy
  have hrew : (a * orient p q x + b * orient p q y) * s =
      a * (orient p q x * s) + b * (orient p q y * s) := by ring
  rw [hrew]
  rcases eq_or_lt_of_le ha with rfl | ha'
  · have hb1 : b = 1 := by linarith
    rw [hb1]; linarith
  · have h1 : a * (orient p q x * s) < a * M := mul_lt_mul_of_pos_left hx' ha'
    have h2 : b * (orient p q y * s) ≤ b * M := mul_le_mul_of_nonneg_left (le_of_lt hy') hb
    have h3 : a * M + b * M = M := by linear_combination M * hab
    linarith

private lemma orient_ne_zero_of_not_collinear {p q r : ℝ × ℝ}
    (h : ¬Collinear ℝ ({p, q, r} : Set (ℝ × ℝ))) : orient p q r ≠ 0 := by
  intro hor
  apply h
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  by_cases hpq : p = q
  · subst hpq
    refine ⟨p, r - p, ?_⟩
    rintro x (hx | hx | hx)
    · exact ⟨0, by rw [hx]; simp⟩
    · exact ⟨0, by rw [hx]; simp⟩
    · exact ⟨1, by rw [hx]; simp⟩
  · refine ⟨p, q - p, ?_⟩
    rintro x (hx | hx | hx)
    · exact ⟨0, by rw [hx]; simp⟩
    · exact ⟨1, by rw [hx]; simp⟩
    · rw [hx]
      unfold orient at hor
      by_cases h1 : q.1 - p.1 ≠ 0
      · refine ⟨(r.1 - p.1) / (q.1 - p.1), ?_⟩
        ext
        · simp only [vadd_eq_add, Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul]
          field_simp
          ring
        · simp only [vadd_eq_add, Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
          field_simp
          linarith
      · push Not at h1
        have h2 : q.2 - p.2 ≠ 0 := by
          intro h2
          apply hpq
          ext <;> linarith
        refine ⟨(r.2 - p.2) / (q.2 - p.2), ?_⟩
        ext
        · simp only [vadd_eq_add, Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul]
          field_simp
          linarith
        · simp only [vadd_eq_add, Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
          field_simp
          ring

private lemma collinear_convexHull {E : Set (ℝ × ℝ)} (hE : Collinear ℝ E) :
    Collinear ℝ (convexHull ℝ E) := by
  rw [collinear_iff_exists_forall_eq_smul_vadd] at hE ⊢
  obtain ⟨p₀, v, hE⟩ := hE
  refine ⟨p₀, v, ?_⟩
  have hconv : Convex ℝ {x : ℝ × ℝ | ∃ t : ℝ, x = t • v +ᵥ p₀} := by
    rintro x ⟨t₁, rfl⟩ y ⟨t₂, rfl⟩ a b ha hb hab
    refine ⟨a * t₁ + b * t₂, ?_⟩
    ext
    · simp only [vadd_eq_add, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      linear_combination p₀.1 * hab
    · simp only [vadd_eq_add, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      linear_combination p₀.2 * hab
  exact convexHull_min hE hconv

private lemma mem_convexHull_triple {a b c x : ℝ × ℝ}
    (hx : x ∈ convexHull ℝ ({a, b, c} : Set (ℝ × ℝ))) :
    ∃ u v w : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w ∧ u + v + w = 1 ∧
      x = u • a + v • b + w • c := by
  have hconv : Convex ℝ {y : ℝ × ℝ | ∃ u v w : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w ∧
      u + v + w = 1 ∧ y = u • a + v • b + w • c} := by
    rintro y₁ ⟨u₁, v₁, w₁, hu₁, hv₁, hw₁, h1, rfl⟩ y₂ ⟨u₂, v₂, w₂, hu₂, hv₂, hw₂, h2, rfl⟩
      α β hα hβ hαβ
    refine ⟨α * u₁ + β * u₂, α * v₁ + β * v₂, α * w₁ + β * w₂,
      by positivity, by positivity, by positivity, by nlinarith, ?_⟩
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
  have hsub : ({a, b, c} : Set (ℝ × ℝ)) ⊆
      {y : ℝ × ℝ | ∃ u v w : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w ∧
        u + v + w = 1 ∧ y = u • a + v • b + w • c} := by
    rintro y (rfl | rfl | rfl)
    · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
    · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
    · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
  exact convexHull_min hsub hconv hx

private lemma orient_lt_of_mem_hull_triple {a b c d : ℝ × ℝ}
    (hd : d ∈ convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)))
    (habc : orient a b c ≠ 0) (hcda : orient c a d ≠ 0) :
    orient b c d * orient b c a < orient b c a * orient b c a := by
  rcases mem_convexHull_triple hd with ⟨u, v, w, hu, hv, hw, hsum, rfl⟩
  have h1 : orient b c (u • a + v • b + w • c) = u * orient b c a := by
    rw [orient_combo3 b c a b c u v w hsum, orient_self_left, orient_self_right]; ring
  have h2 : orient c a (u • a + v • b + w • c) = v * orient c a b := by
    rw [orient_combo3 c a a b c u v w hsum, orient_self_right, orient_self_left]; ring
  have hv_pos : 0 < v := by
    rcases lt_or_eq_of_le hv with hlt | heq
    · exact hlt
    · exfalso; apply hcda; rw [h2, ← heq]; ring
  have hu_lt : u < 1 := by linarith
  have hsq : 0 < orient b c a * orient b c a := by
    rw [orient_cyclic]
    exact mul_self_pos.mpr habc
  rw [h1]
  nlinarith

private lemma four_convex_of_same_sign {a b c d e : ℝ × ℝ}
    (hde : d ≠ e)
    (hd : d ∈ convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)))
    (he : e ∈ convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)))
    (habc : orient a b c ≠ 0)
    (hcad : orient c a d ≠ 0) (hcae : orient c a e ≠ 0)
    (habd : orient a b d ≠ 0) (habe : orient a b e ≠ 0)
    (hsame : 0 < orient d e a * orient d e b) :
    ¬∃ t ∈ ({a, b, d, e} : Set (ℝ × ℝ)),
      t ∈ convexHull ℝ (({a, b, d, e} : Set (ℝ × ℝ)) \ {t}) := by
  rintro ⟨t, ht, hmem⟩
  rcases ht with ht | ht | ht | ht
  · -- t = a
    rw [ht] at hmem
    have hdiff : ({a, b, d, e} : Set (ℝ × ℝ)) \ {a} ⊆ {b, d, e} := by
      rintro x ⟨hx, hxa⟩
      rcases hx with rfl | rfl | rfl | rfl
      · exact absurd rfl hxa
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    have hmem' := convexHull_mono hdiff hmem
    have hsub : ({b, d, e} : Set (ℝ × ℝ)) ⊆
        {x | orient b c x * orient b c a < orient b c a * orient b c a} := by
      rintro x (hx | hx | hx) <;> rw [hx]
      · change orient b c b * orient b c a < orient b c a * orient b c a
        rw [orient_self_left, zero_mul, orient_cyclic]
        exact mul_self_pos.mpr habc
      · exact orient_lt_of_mem_hull_triple hd habc hcad
      · exact orient_lt_of_mem_hull_triple he habc hcae
    have hlt : orient b c a * orient b c a < orient b c a * orient b c a :=
      convexHull_min hsub (convex_orient_mul_lt b c (orient b c a) (orient b c a * orient b c a)) hmem'
    exact lt_irrefl _ hlt
  · -- t = b
    rw [ht] at hmem
    have hdiff : ({a, b, d, e} : Set (ℝ × ℝ)) \ {b} ⊆ {a, d, e} := by
      rintro x ⟨hx, hxb⟩
      rcases hx with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact absurd rfl hxb
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    have hmem' := convexHull_mono hdiff hmem
    have hcab : orient c a b ≠ 0 := by rwa [orient_cyclic, orient_cyclic]
    have hd' : d ∈ convexHull ℝ ({b, c, a} : Set (ℝ × ℝ)) := by
      refine convexHull_mono ?_ hd
      rintro x (rfl | rfl | rfl) <;> simp
    have he' : e ∈ convexHull ℝ ({b, c, a} : Set (ℝ × ℝ)) := by
      refine convexHull_mono ?_ he
      rintro x (rfl | rfl | rfl) <;> simp
    have hsub : ({a, d, e} : Set (ℝ × ℝ)) ⊆
        {x | orient c a x * orient c a b < orient c a b * orient c a b} := by
      rintro x (hx | hx | hx) <;> rw [hx]
      · change orient c a a * orient c a b < orient c a b * orient c a b
        rw [orient_self_right, zero_mul]
        exact mul_self_pos.mpr hcab
      · exact orient_lt_of_mem_hull_triple hd' (by rwa [orient_cyclic]) habd
      · exact orient_lt_of_mem_hull_triple he' (by rwa [orient_cyclic]) habe
    have hlt : orient c a b * orient c a b < orient c a b * orient c a b :=
      convexHull_min hsub (convex_orient_mul_lt c a (orient c a b) (orient c a b * orient c a b)) hmem'
    exact lt_irrefl _ hlt
  · -- t = d
    rw [ht] at hmem
    have hdiff : ({a, b, d, e} : Set (ℝ × ℝ)) \ {d} ⊆ {a, b, e} := by
      rintro x ⟨hx, hxd⟩
      rcases hx with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact absurd rfl hxd
      · exact Or.inr (Or.inr rfl)
    have hmem' := convexHull_mono hdiff hmem
    rcases mem_convexHull_triple hmem' with ⟨u, v, w, hu, hv, hw, hsum, hdeq⟩
    have h0 : 0 = u * orient d e a + v * orient d e b := by
      have := congrArg (orient d e) hdeq
      rw [orient_self_left, orient_combo3 d e a b e u v w hsum, orient_self_right] at this
      linarith
    have huv : u = 0 ∧ v = 0 := by
      have ha_ne : orient d e a ≠ 0 := by intro h; rw [h, zero_mul] at hsame; linarith
      rcases lt_or_gt_of_ne ha_ne with ha_neg | ha_pos
      · have hb_neg : orient d e b < 0 := by nlinarith
        constructor <;> nlinarith
      · have hb_pos : 0 < orient d e b := by nlinarith
        constructor <;> nlinarith
    have hw1 : w = 1 := by linarith [huv.1, huv.2]
    rw [huv.1, huv.2, hw1] at hdeq
    simp at hdeq
    exact hde hdeq
  · -- t = e
    rw [ht] at hmem
    have hdiff : ({a, b, d, e} : Set (ℝ × ℝ)) \ {e} ⊆ {a, b, d} := by
      rintro x ⟨hx, hxe⟩
      rcases hx with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exact absurd rfl hxe
    have hmem' := convexHull_mono hdiff hmem
    rcases mem_convexHull_triple hmem' with ⟨u, v, w, hu, hv, hw, hsum, heeq⟩
    have h0 : 0 = u * orient d e a + v * orient d e b := by
      have := congrArg (orient d e) heeq
      rw [orient_self_right, orient_combo3 d e a b d u v w hsum, orient_self_left] at this
      linarith
    have huv : u = 0 ∧ v = 0 := by
      have ha_ne : orient d e a ≠ 0 := by intro h; rw [h, zero_mul] at hsame; linarith
      rcases lt_or_gt_of_ne ha_ne with ha_neg | ha_pos
      · have hb_neg : orient d e b < 0 := by nlinarith
        constructor <;> nlinarith
      · have hb_pos : 0 < orient d e b := by nlinarith
        constructor <;> nlinarith
    have hw1 : w = 1 := by linarith [huv.1, huv.2]
    rw [huv.1, huv.2, hw1] at heeq
    simp at heeq
    exact hde heeq.symm

/-- Unit 1: PutnamBench.putnam_1962_a1 (Putnam 1962 A1). Prove exactly this statement; do not change it. -/
theorem proof (S : Set (ℝ × ℝ))
(hS : S.ncard = 5)
(hnoncol : ∀ s ⊆ S, s.ncard = 3 → ¬Collinear ℝ s)
: ∃ T ⊆ S, T.ncard = 4 ∧ ¬∃ t ∈ T, t ∈ convexHull ℝ (T \ {t}) := by
  classical
  have hSfin : S.Finite := Set.finite_of_ncard_ne_zero (by omega)
  let Sf : Finset (ℝ × ℝ) := hSfin.toFinset
  have hSf_coe : (Sf : Set (ℝ × ℝ)) = S := hSfin.coe_toFinset
  have hSf_card : Sf.card = 5 := by
    rw [← Set.ncard_coe_finset Sf, hSf_coe, hS]
  let C : Finset (Finset (ℝ × ℝ)) :=
    Sf.powerset.filter (fun E => S ⊆ convexHull ℝ (E : Set (ℝ × ℝ)))
  have hC_ne : C.Nonempty := by
    refine ⟨Sf, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _), ?_⟩⟩
    rw [hSf_coe]
    exact subset_convexHull ℝ S
  obtain ⟨E, hEC, hEmin⟩ := Finset.exists_min_image C Finset.card hC_ne
  have hEsub : E ⊆ Sf := Finset.mem_powerset.mp (Finset.mem_filter.mp hEC).1
  have hEcov : S ⊆ convexHull ℝ (E : Set (ℝ × ℝ)) := (Finset.mem_filter.mp hEC).2
  have hEext : ∀ t ∈ (E : Set (ℝ × ℝ)), t ∉ convexHull ℝ ((E : Set (ℝ × ℝ)) \ {t}) := by
    intro t ht hmem
    have hEsub_hull : (E : Set (ℝ × ℝ)) ⊆ convexHull ℝ ((E : Set (ℝ × ℝ)) \ {t}) := by
      intro x hx
      by_cases hxt : x = t
      · rwa [hxt]
      · exact subset_convexHull ℝ _ ⟨hx, hxt⟩
    have hcov' : S ⊆ convexHull ℝ (((E.erase t) : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) := by
      rw [Finset.coe_erase]
      exact hEcov.trans (convexHull_min hEsub_hull (convex_convexHull ℝ _))
    have hmemC : E.erase t ∈ C :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ((Finset.erase_subset t E).trans hEsub), hcov'⟩
    have hle := hEmin (E.erase t) hmemC
    have hlt : (E.erase t).card < E.card := Finset.card_erase_lt_of_mem ht
    omega
  have hEcard_ge : 3 ≤ E.card := by
    by_contra hlt
    push Not at hlt
    have hEcol : Collinear ℝ (E : Set (ℝ × ℝ)) := by
      have hle2 : E.card ≤ 2 := by omega
      rcases Nat.le_succ_iff.mp hle2 with hle1 | heq2
      · rw [collinear_iff_exists_forall_eq_smul_vadd]
        rcases E.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
        · exact ⟨0, 0, by simp⟩
        · refine ⟨p₀, 0, fun x hx => ⟨0, ?_⟩⟩
          simp [Finset.card_le_one.mp hle1 x hx p₀ hp₀]
      · obtain ⟨x, y, -, rfl⟩ := Finset.card_eq_two.mp heq2
        simpa using collinear_pair ℝ x y
    have hHcol : Collinear ℝ (convexHull ℝ (E : Set (ℝ × ℝ))) := collinear_convexHull hEcol
    have hScol : Collinear ℝ S := hHcol.subset hEcov
    obtain ⟨s, hs, hscard⟩ := Finset.exists_subset_card_eq (by omega : 3 ≤ Sf.card)
    have hsS : (s : Set (ℝ × ℝ)) ⊆ S := by rw [← hSf_coe]; exact_mod_cast hs
    have hsncard : (s : Set (ℝ × ℝ)).ncard = 3 := by rw [Set.ncard_coe_finset, hscard]
    exact hnoncol (s : Set (ℝ × ℝ)) hsS hsncard (hScol.subset hsS)
  have hEcard_le : E.card ≤ 5 := by
    calc E.card ≤ Sf.card := Finset.card_le_card hEsub
      _ = 5 := hSf_card
  have hcases : E.card = 3 ∨ E.card = 4 ∨ E.card = 5 := by omega
  rcases hcases with h3 | h4 | h5
  · -- E.card = 3
    obtain ⟨a, b, c, hab, hac, hbc, hEeq⟩ := Finset.card_eq_three.mp h3
    have hrem_card : (Sf \ E).card = 2 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hEsub, hSf_card, h3]
    obtain ⟨d, e, hde, hremeq⟩ := Finset.card_eq_two.mp hrem_card
    have hd_sdiff : d ∈ Sf \ E := by rw [hremeq]; simp
    have he_sdiff : e ∈ Sf \ E := by rw [hremeq]; simp
    have hmemS : ∀ x, x ∈ ({a, b, c, d, e} : Set (ℝ × ℝ)) → x ∈ S := by
      intro x hx
      rw [← hSf_coe]
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact hEsub (hEeq ▸ by simp)
      · exact hEsub (hEeq ▸ by simp)
      · exact hEsub (hEeq ▸ by simp)
      · exact (Finset.mem_sdiff.mp hd_sdiff).1
      · exact (Finset.mem_sdiff.mp he_sdiff).1
    have hnotE : d ∉ E ∧ e ∉ E :=
      ⟨(Finset.mem_sdiff.mp hd_sdiff).2, (Finset.mem_sdiff.mp he_sdiff).2⟩
    have had : a ≠ d := fun h => hnotE.1 (h ▸ hEeq ▸ by simp)
    have hae : a ≠ e := fun h => hnotE.2 (h ▸ hEeq ▸ by simp)
    have hbd : b ≠ d := fun h => hnotE.1 (h ▸ hEeq ▸ by simp)
    have hbe : b ≠ e := fun h => hnotE.2 (h ▸ hEeq ▸ by simp)
    have hcd : c ≠ d := fun h => hnotE.1 (h ▸ hEeq ▸ by simp)
    have hce : c ≠ e := fun h => hnotE.2 (h ▸ hEeq ▸ by simp)
    have hEset : (E : Set (ℝ × ℝ)) = {a, b, c} := by rw [hEeq]; simp
    have hd_hull : d ∈ convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)) := by
      rw [← hEset]; exact hEcov (hmemS d (by simp))
    have he_hull : e ∈ convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)) := by
      rw [← hEset]; exact hEcov (hmemS e (by simp))
    have hor : ∀ x y z : ℝ × ℝ, x ∈ S → y ∈ S → z ∈ S →
        x ≠ y → x ≠ z → y ≠ z → orient x y z ≠ 0 := by
      intro x y z hx hy hz hxy hxz hyz
      apply orient_ne_zero_of_not_collinear
      apply hnoncol {x, y, z}
      · rintro w (rfl | rfl | rfl) <;> assumption
      · have hfin : ({x, y, z} : Finset (ℝ × ℝ)).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_pair hyz]
          simp [hxy, hxz]
        have hcoe : (({x, y, z} : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) = {x, y, z} := by simp
        rw [← hcoe, Set.ncard_coe_finset]; exact hfin
    have hS_a : a ∈ S := hmemS a (by simp)
    have hS_b : b ∈ S := hmemS b (by simp)
    have hS_c : c ∈ S := hmemS c (by simp)
    have hS_d : d ∈ S := hmemS d (by simp)
    have hS_e : e ∈ S := hmemS e (by simp)
    have hda : orient d e a ≠ 0 := hor d e a hS_d hS_e hS_a hde had.symm hae.symm
    have hdb : orient d e b ≠ 0 := hor d e b hS_d hS_e hS_b hde hbd.symm hbe.symm
    have hdc : orient d e c ≠ 0 := hor d e c hS_d hS_e hS_c hde hcd.symm hce.symm
    have hpigeon : 0 < orient d e a * orient d e b ∨
                   0 < orient d e b * orient d e c ∨
                   0 < orient d e c * orient d e a := by
      rcases lt_or_gt_of_ne hda with ha1 | ha2 <;>
      rcases lt_or_gt_of_ne hdb with hb1 | hb2 <;>
      rcases lt_or_gt_of_ne hdc with hc1 | hc2
      · exact Or.inl (mul_pos_of_neg_of_neg ha1 hb1)
      · exact Or.inl (mul_pos_of_neg_of_neg ha1 hb1)
      · exact Or.inr (Or.inr (mul_pos_of_neg_of_neg hc1 ha1))
      · exact Or.inr (Or.inl (mul_pos hb2 hc2))
      · exact Or.inr (Or.inl (mul_pos_of_neg_of_neg hb1 hc1))
      · exact Or.inr (Or.inr (mul_pos hc2 ha2))
      · exact Or.inl (mul_pos ha2 hb2)
      · exact Or.inl (mul_pos ha2 hb2)
    rcases hpigeon with h_ab | h_bc | h_ca
    · refine ⟨{a, b, d, e}, ?_, ?_, ?_⟩
      · rintro x (rfl | rfl | rfl | rfl) <;> assumption
      · have hcard4 : ({a, b, d, e} : Finset (ℝ × ℝ)).card = 4 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hde]
          · simp [hbd, hbe]
          · simp [hab, had, hae]
        have hcoe : (({a, b, d, e} : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) = {a, b, d, e} := by simp
        rw [← hcoe, Set.ncard_coe_finset]; exact hcard4
      · exact four_convex_of_same_sign hde hd_hull he_hull
          (hor a b c hS_a hS_b hS_c hab hac hbc)
          (hor c a d hS_c hS_a hS_d hac.symm hcd had)
          (hor c a e hS_c hS_a hS_e hac.symm hce hae)
          (hor a b d hS_a hS_b hS_d hab had hbd)
          (hor a b e hS_a hS_b hS_e hab hae hbe)
          h_ab
    · refine ⟨{b, c, d, e}, ?_, ?_, ?_⟩
      · rintro x (rfl | rfl | rfl | rfl) <;> assumption
      · have hcard4 : ({b, c, d, e} : Finset (ℝ × ℝ)).card = 4 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hde]
          · simp [hcd, hce]
          · simp [hbc, hbd, hbe]
        have hcoe : (({b, c, d, e} : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) = {b, c, d, e} := by simp
        rw [← hcoe, Set.ncard_coe_finset]; exact hcard4
      · have hd' : d ∈ convexHull ℝ ({b, c, a} : Set (ℝ × ℝ)) :=
          convexHull_mono (by rintro x (rfl | rfl | rfl) <;> simp) hd_hull
        have he' : e ∈ convexHull ℝ ({b, c, a} : Set (ℝ × ℝ)) :=
          convexHull_mono (by rintro x (rfl | rfl | rfl) <;> simp) he_hull
        exact four_convex_of_same_sign hde hd' he'
          (hor b c a hS_b hS_c hS_a hbc hab.symm hac.symm)
          (hor a b d hS_a hS_b hS_d hab had hbd)
          (hor a b e hS_a hS_b hS_e hab hae hbe)
          (hor b c d hS_b hS_c hS_d hbc hbd hcd)
          (hor b c e hS_b hS_c hS_e hbc hbe hce)
          h_bc
    · refine ⟨{c, a, d, e}, ?_, ?_, ?_⟩
      · rintro x (rfl | rfl | rfl | rfl) <;> assumption
      · have hcard4 : ({c, a, d, e} : Finset (ℝ × ℝ)).card = 4 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hde]
          · simp [had, hae]
          · simp [hac.symm, hcd, hce]
        have hcoe : (({c, a, d, e} : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) = {c, a, d, e} := by simp
        rw [← hcoe, Set.ncard_coe_finset]; exact hcard4
      · have hd' : d ∈ convexHull ℝ ({c, a, b} : Set (ℝ × ℝ)) :=
          convexHull_mono (by rintro x (rfl | rfl | rfl) <;> simp) hd_hull
        have he' : e ∈ convexHull ℝ ({c, a, b} : Set (ℝ × ℝ)) :=
          convexHull_mono (by rintro x (rfl | rfl | rfl) <;> simp) he_hull
        exact four_convex_of_same_sign hde hd' he'
          (hor c a b hS_c hS_a hS_b hac.symm hbc.symm hab)
          (hor b c d hS_b hS_c hS_d hbc hbd hcd)
          (hor b c e hS_b hS_c hS_e hbc hbe hce)
          (hor c a d hS_c hS_a hS_d hac.symm hcd had)
          (hor c a e hS_c hS_a hS_e hac.symm hce hae)
          h_ca
  · -- E.card = 4
    refine ⟨(E : Set (ℝ × ℝ)), ?_, ?_, ?_⟩
    · rw [← hSf_coe]; exact_mod_cast hEsub
    · rw [Set.ncard_coe_finset, h4]
    · rintro ⟨t, ht, hmem⟩
      exact hEext t ht hmem
  · -- E.card = 5
    obtain ⟨T, hTE, hTcard⟩ := Finset.exists_subset_card_eq (by omega : 4 ≤ E.card)
    refine ⟨(T : Set (ℝ × ℝ)), ?_, ?_, ?_⟩
    · rw [← hSf_coe]; exact_mod_cast (hTE.trans hEsub)
    · rw [Set.ncard_coe_finset, hTcard]
    · rintro ⟨t, ht, hmem⟩
      have hsub : (T : Set (ℝ × ℝ)) \ {t} ⊆ (E : Set (ℝ × ℝ)) \ {t} :=
        Set.sdiff_subset_sdiff_left (by exact_mod_cast hTE)
      exact hEext t (hTE ht) (convexHull_mono hsub hmem)

end Thsis.Unit1
