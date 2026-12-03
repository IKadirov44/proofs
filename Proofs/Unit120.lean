import Statements.PutnamBench.Putnam1978A6

open Set Real
open PutnamBench

namespace Thsis.Unit120

private lemma two_circle_inter_le_two_pts (P Q : EuclideanSpace ℝ (Fin 2)) (hPQ : P ≠ Q)
    (R₁ R₂ R₃ : EuclideanSpace ℝ (Fin 2))
    (h1 : dist P R₁ = 1 ∧ dist Q R₁ = 1)
    (h2 : dist P R₂ = 1 ∧ dist Q R₂ = 1)
    (h3 : dist P R₃ = 1 ∧ dist Q R₃ = 1) :
    R₁ = R₂ ∨ R₁ = R₃ ∨ R₂ = R₃ := by
  have hdist : ∀ R : EuclideanSpace ℝ (Fin 2), dist P R = 1 ∧ dist Q R = 1 →
      (P.ofLp 0 - R.ofLp 0) ^ 2 + (P.ofLp 1 - R.ofLp 1) ^ 2 = 1 ∧
      (Q.ofLp 0 - R.ofLp 0) ^ 2 + (Q.ofLp 1 - R.ofLp 1) ^ 2 = 1 := by
    intro R ⟨hPR, hQR⟩
    have hPsq : dist P R ^ 2 = 1 := by rw [hPR]; norm_num
    have hQsq : dist Q R ^ 2 = 1 := by rw [hQR]; norm_num
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two] at hPsq hQsq
    simp only [Real.dist_eq, sq_abs] at hPsq hQsq
    exact ⟨hPsq, hQsq⟩
  have hR1 := hdist R₁ h1
  have hR2 := hdist R₂ h2
  have hR3 := hdist R₃ h3
  set p0 := P.ofLp 0; set p1 := P.ofLp 1
  set q0 := Q.ofLp 0; set q1 := Q.ofLp 1
  have hne_coord : p0 ≠ q0 ∨ p1 ≠ q1 := by
    by_contra h
    push Not at h
    apply hPQ
    ext i
    fin_cases i
    · exact h.1
    · exact h.2
  have hquad_three : ∀ (A B C y₁ y₂ y₃ : ℝ), A ≠ 0 →
      A * y₁ ^ 2 + B * y₁ + C = 0 →
      A * y₂ ^ 2 + B * y₂ + C = 0 →
      A * y₃ ^ 2 + B * y₃ + C = 0 →
      y₁ = y₂ ∨ y₁ = y₃ ∨ y₂ = y₃ := by
    intro A B C y₁ y₂ y₃ hA e1 e2 e3
    by_contra h
    push Not at h
    have d12 : (y₁ - y₂) * (A * (y₁ + y₂) + B) = 0 := by linear_combination e1 - e2
    have d13 : (y₁ - y₃) * (A * (y₁ + y₃) + B) = 0 := by linear_combination e1 - e3
    have f12 : A * (y₁ + y₂) + B = 0 := (mul_eq_zero.mp d12).resolve_left (sub_ne_zero.mpr h.1)
    have f13 : A * (y₁ + y₃) + B = 0 := (mul_eq_zero.mp d13).resolve_left (sub_ne_zero.mpr h.2.1)
    have f23 : A * (y₂ - y₃) = 0 := by linear_combination f12 - f13
    exact h.2.2 (sub_eq_zero.mp ((mul_eq_zero.mp f23).resolve_left hA))
  rcases hne_coord with hdx | hdy
  · set dx := q0 - p0
    set dy := q1 - p1
    have hdx_ne : dx ≠ 0 := sub_ne_zero.mpr hdx.symm
    have hlin : ∀ r0 r1 : ℝ,
        (p0 - r0) ^ 2 + (p1 - r1) ^ 2 = 1 →
        (q0 - r0) ^ 2 + (q1 - r1) ^ 2 = 1 →
        ((dx ^ 2 + dy ^ 2) / dx ^ 2) * r1 ^ 2 +
          (-2 * p1 - 2 * dy * ((q0 ^ 2 + q1 ^ 2 - p0 ^ 2 - p1 ^ 2) / (2 * dx) - p0) / dx) * r1 +
          (((q0 ^ 2 + q1 ^ 2 - p0 ^ 2 - p1 ^ 2) / (2 * dx) - p0) ^ 2 + p1 ^ 2 - 1) = 0 ∧
        2 * dx * r0 + 2 * dy * r1 = q0 ^ 2 + q1 ^ 2 - p0 ^ 2 - p1 ^ 2 := by
      intro r0 r1 hp hq
      have hl : 2 * dx * r0 + 2 * dy * r1 = q0 ^ 2 + q1 ^ 2 - p0 ^ 2 - p1 ^ 2 := by
        dsimp only [dx, dy]
        linear_combination hp - hq
      refine ⟨?_, hl⟩
      have hr0 : r0 = (q0 ^ 2 + q1 ^ 2 - p0 ^ 2 - p1 ^ 2) / (2 * dx) - (dy / dx) * r1 := by
        field_simp [hdx_ne]
        linear_combination hl
      rw [hr0] at hp
      field_simp [hdx_ne] at hp ⊢
      linear_combination hp
    have hA_ne : (dx ^ 2 + dy ^ 2) / dx ^ 2 ≠ 0 := by
      have : 0 < dx ^ 2 := sq_pos_of_ne_zero hdx_ne
      positivity
    obtain ⟨hq1, hl1⟩ := hlin (R₁.ofLp 0) (R₁.ofLp 1) hR1.1 hR1.2
    obtain ⟨hq2, hl2⟩ := hlin (R₂.ofLp 0) (R₂.ofLp 1) hR2.1 hR2.2
    obtain ⟨hq3, hl3⟩ := hlin (R₃.ofLp 0) (R₃.ofLp 1) hR3.1 hR3.2
    rcases hquad_three _ _ _ (R₁.ofLp 1) (R₂.ofLp 1) (R₃.ofLp 1) hA_ne hq1 hq2 hq3 with h12 | h13 | h23
    · left
      have hx : 2 * dx * (R₁.ofLp 0 - R₂.ofLp 0) = 0 := by linear_combination hl1 - hl2 + (-2 * dy) * h12
      have hx' : R₁.ofLp 0 = R₂.ofLp 0 := sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left (by simp [hdx_ne]))
      ext i; fin_cases i <;> assumption
    · right; left
      have hx : 2 * dx * (R₁.ofLp 0 - R₃.ofLp 0) = 0 := by linear_combination hl1 - hl3 + (-2 * dy) * h13
      have hx' : R₁.ofLp 0 = R₃.ofLp 0 := sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left (by simp [hdx_ne]))
      ext i; fin_cases i <;> assumption
    · right; right
      have hx : 2 * dx * (R₂.ofLp 0 - R₃.ofLp 0) = 0 := by linear_combination hl2 - hl3 + (-2 * dy) * h23
      have hx' : R₂.ofLp 0 = R₃.ofLp 0 := sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left (by simp [hdx_ne]))
      ext i; fin_cases i <;> assumption
  · set dx := q0 - p0
    set dy := q1 - p1
    have hdy_ne : dy ≠ 0 := sub_ne_zero.mpr hdy.symm
    have hlin : ∀ r0 r1 : ℝ,
        (p0 - r0) ^ 2 + (p1 - r1) ^ 2 = 1 →
        (q0 - r0) ^ 2 + (q1 - r1) ^ 2 = 1 →
        ((dx ^ 2 + dy ^ 2) / dy ^ 2) * r0 ^ 2 +
          (-2 * p0 - 2 * dx * ((q0 ^ 2 + q1 ^ 2 - p0 ^ 2 - p1 ^ 2) / (2 * dy) - p1) / dy) * r0 +
          (((q0 ^ 2 + q1 ^ 2 - p0 ^ 2 - p1 ^ 2) / (2 * dy) - p1) ^ 2 + p0 ^ 2 - 1) = 0 ∧
        2 * dx * r0 + 2 * dy * r1 = q0 ^ 2 + q1 ^ 2 - p0 ^ 2 - p1 ^ 2 := by
      intro r0 r1 hp hq
      have hl : 2 * dx * r0 + 2 * dy * r1 = q0 ^ 2 + q1 ^ 2 - p0 ^ 2 - p1 ^ 2 := by
        dsimp only [dx, dy]
        linear_combination hp - hq
      refine ⟨?_, hl⟩
      have hr1 : r1 = (q0 ^ 2 + q1 ^ 2 - p0 ^ 2 - p1 ^ 2) / (2 * dy) - (dx / dy) * r0 := by
        field_simp [hdy_ne]
        linear_combination hl
      rw [hr1] at hp
      field_simp [hdy_ne] at hp ⊢
      linear_combination hp
    have hA_ne : (dx ^ 2 + dy ^ 2) / dy ^ 2 ≠ 0 := by
      have : 0 < dy ^ 2 := sq_pos_of_ne_zero hdy_ne
      positivity
    obtain ⟨hq1, hl1⟩ := hlin (R₁.ofLp 0) (R₁.ofLp 1) hR1.1 hR1.2
    obtain ⟨hq2, hl2⟩ := hlin (R₂.ofLp 0) (R₂.ofLp 1) hR2.1 hR2.2
    obtain ⟨hq3, hl3⟩ := hlin (R₃.ofLp 0) (R₃.ofLp 1) hR3.1 hR3.2
    rcases hquad_three _ _ _ (R₁.ofLp 0) (R₂.ofLp 0) (R₃.ofLp 0) hA_ne hq1 hq2 hq3 with h12 | h13 | h23
    · left
      have hy : 2 * dy * (R₁.ofLp 1 - R₂.ofLp 1) = 0 := by linear_combination hl1 - hl2 + (-2 * dx) * h12
      have hy' : R₁.ofLp 1 = R₂.ofLp 1 := sub_eq_zero.mp ((mul_eq_zero.mp hy).resolve_left (by simp [hdy_ne]))
      ext i; fin_cases i <;> assumption
    · right; left
      have hy : 2 * dy * (R₁.ofLp 1 - R₃.ofLp 1) = 0 := by linear_combination hl1 - hl3 + (-2 * dx) * h13
      have hy' : R₁.ofLp 1 = R₃.ofLp 1 := sub_eq_zero.mp ((mul_eq_zero.mp hy).resolve_left (by simp [hdy_ne]))
      ext i; fin_cases i <;> assumption
    · right; right
      have hy : 2 * dy * (R₂.ofLp 1 - R₃.ofLp 1) = 0 := by linear_combination hl2 - hl3 + (-2 * dx) * h23
      have hy' : R₂.ofLp 1 = R₃.ofLp 1 := sub_eq_zero.mp ((mul_eq_zero.mp hy).resolve_left (by simp [hdy_ne]))
      ext i; fin_cases i <;> assumption

private lemma card_prod_off_diag {α : Type*} [DecidableEq α] (s : Finset α) :
    ((s ×ˢ s).filter (fun p => p.1 ≠ p.2)).card = s.card * (s.card - 1) := by
  have hpart := Finset.card_filter_add_card_filter_not (s := s ×ˢ s) (p := fun p : α × α => p.1 ≠ p.2)
  have hdiag : ((s ×ˢ s).filter (fun p : α × α => ¬p.1 ≠ p.2)) = s.image (fun x => (x, x)) := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_product, not_not, Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hx, hy⟩, rfl⟩
      exact ⟨x, hx, rfl, rfl⟩
    · rintro ⟨z, hz, rfl, rfl⟩
      exact ⟨⟨hz, hz⟩, rfl⟩
  rw [hdiag, Finset.card_image_of_injective _ (fun x y h => (Prod.mk.inj h).1), Finset.card_product] at hpart
  rcases Nat.eq_zero_or_pos s.card with h0 | hpos
  · simp [h0] at hpart ⊢; omega
  · have : s.card * s.card = s.card * (s.card - 1) + s.card := by
      calc s.card * s.card = s.card * ((s.card - 1) + 1) := by congr 1; omega
        _ = s.card * (s.card - 1) + s.card := by ring
    omega

/-- Unit 120: PutnamBench.putnam_1978_a6 (Putnam 1978 A6). Prove exactly this statement; do not change it. -/
theorem proof (S : Finset (EuclideanSpace ℝ (Fin 2)))
(n : ℕ)
(hn : n = S.card)
(npos : n > 0)
: ({pair : Set (EuclideanSpace ℝ (Fin 2)) | ∃ P ∈ S, ∃ Q ∈ S, pair = {P, Q} ∧ dist P Q = 1}.ncard < 2 * (n : ℝ) ^ ((3 : ℝ) / 2)) := by
  classical
  let Adj : Finset (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
    (S ×ˢ S).filter (fun p => dist p.1 p.2 = 1)
  let mkPair : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → Finset (EuclideanSpace ℝ (Fin 2)) :=
    fun p => ({p.1, p.2} : Finset (EuclideanSpace ℝ (Fin 2)))
  let E_fin : Finset (Finset (EuclideanSpace ℝ (Fin 2))) := Adj.image mkPair
  have hE_set : {pair : Set (EuclideanSpace ℝ (Fin 2)) | ∃ P ∈ S, ∃ Q ∈ S, pair = {P, Q} ∧ dist P Q = 1} =
      (E_fin.image (fun e : Finset (EuclideanSpace ℝ (Fin 2)) => (e : Set (EuclideanSpace ℝ (Fin 2)))) :
        Finset (Set (EuclideanSpace ℝ (Fin 2)))) := by
    ext pair
    simp only [mem_ofPred_eq, Finset.mem_coe, Finset.mem_image, E_fin, Adj, mkPair,
      Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨P, hP, Q, hQ, rfl, hdist⟩
      exact ⟨{P, Q}, ⟨(P, Q), ⟨⟨hP, hQ⟩, hdist⟩, rfl⟩, by simp⟩
    · rintro ⟨e, ⟨⟨P, Q⟩, ⟨⟨hP, hQ⟩, hdist⟩, rfl⟩, rfl⟩
      exact ⟨P, hP, Q, hQ, by simp, hdist⟩
  have hncard : {pair : Set (EuclideanSpace ℝ (Fin 2)) | ∃ P ∈ S, ∃ Q ∈ S, pair = {P, Q} ∧ dist P Q = 1}.ncard =
      E_fin.card := by
    rw [hE_set, Set.ncard_coe_finset, Finset.card_image_of_injective _ Finset.coe_injective]
  let e := E_fin.card
  have hAdj_card : Adj.card = 2 * e := by
    have hfib := Finset.card_eq_sum_card_fiberwise (f := mkPair) (s := Adj) (t := E_fin)
      (fun p hp => Finset.mem_image_of_mem mkPair hp)
    have htwo : ∀ p_set ∈ E_fin, (Adj.filter (fun p => mkPair p = p_set)).card = 2 := by
      intro p_set hp_set
      rcases Finset.mem_image.mp hp_set with ⟨⟨P, Q⟩, hPQ_adj, rfl⟩
      have hPQ_mem := Finset.mem_filter.mp hPQ_adj
      have hP : P ∈ S := (Finset.mem_product.mp hPQ_mem.1).1
      have hQ : Q ∈ S := (Finset.mem_product.mp hPQ_mem.1).2
      have hdist : dist P Q = 1 := hPQ_mem.2
      have hne : P ≠ Q := by
        intro h
        subst h
        simp at hdist
      have hfib_eq : Adj.filter (fun p => mkPair p = mkPair (P, Q)) = ({(P, Q), (Q, P)} : Finset _) := by
        ext ⟨A, B⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton,
          Prod.mk.injEq, Adj, mkPair]
        constructor
        · rintro ⟨⟨⟨hA, hB⟩, hAB⟩, hset⟩
          have hA_in : A ∈ ({P, Q} : Finset _) := by rw [← hset]; simp
          have hB_in : B ∈ ({P, Q} : Finset _) := by rw [← hset]; simp
          have hAB_ne : A ≠ B := by intro h; subst h; simp at hAB
          simp only [Finset.mem_insert, Finset.mem_singleton] at hA_in hB_in
          rcases hA_in with rfl | rfl <;> rcases hB_in with rfl | rfl
          · exact absurd rfl hAB_ne
          · left; exact ⟨rfl, rfl⟩
          · right; exact ⟨rfl, rfl⟩
          · exact absurd rfl hAB_ne
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨⟨⟨hP, hQ⟩, hdist⟩, rfl⟩
          · refine ⟨⟨⟨hQ, hP⟩, by rw [dist_comm]; exact hdist⟩, ?_⟩
            ext x; simp [or_comm]
      rw [hfib_eq, Finset.card_pair]
      intro h
      exact hne (Prod.mk.inj h).1
    rw [hfib, Finset.sum_congr rfl htwo, Finset.sum_const, smul_eq_mul, mul_comm]
  let deg : EuclideanSpace ℝ (Fin 2) → ℕ := fun R => (S.filter (fun P => dist P R = 1)).card
  have hsum_deg : ∑ R ∈ S, deg R = 2 * e := by
    rw [← hAdj_card]
    dsimp only [deg, Adj]
    simp_rw [Finset.card_filter]
    rw [Finset.sum_product_right]
  have hdouble_count : ∑ R ∈ S, deg R * (deg R - 1) ≤ 2 * (n * (n - 1)) := by
    have hlhs : ∑ R ∈ S, deg R * (deg R - 1) =
        ∑ R ∈ S, ∑ p ∈ (S ×ˢ S).filter (fun pq => pq.1 ≠ pq.2),
          if dist p.1 R = 1 ∧ dist p.2 R = 1 then 1 else 0 := by
      refine Finset.sum_congr rfl (fun R _ => ?_)
      rw [← card_prod_off_diag (S.filter (fun P => dist P R = 1))]
      have hsub : ((S.filter (fun P => dist P R = 1)) ×ˢ (S.filter (fun P => dist P R = 1))).filter
          (fun pq => pq.1 ≠ pq.2) =
          ((S ×ˢ S).filter (fun pq => pq.1 ≠ pq.2)).filter (fun pq => dist pq.1 R = 1 ∧ dist pq.2 R = 1) := by
        ext ⟨A, B⟩
        simp only [Finset.mem_filter, Finset.mem_product]
        tauto
      rw [hsub, Finset.card_filter, Finset.sum_filter]
    have hrhs : ∑ p ∈ (S ×ˢ S).filter (fun pq => pq.1 ≠ pq.2),
        (S.filter (fun R => dist p.1 R = 1 ∧ dist p.2 R = 1)).card ≤ 2 * (n * (n - 1)) := by
      have hle2 : ∀ p ∈ (S ×ˢ S).filter (fun pq => pq.1 ≠ pq.2),
          (S.filter (fun R => dist p.1 R = 1 ∧ dist p.2 R = 1)).card ≤ 2 := by
        intro ⟨P, Q⟩ hp
        have hPQ : P ≠ Q := (Finset.mem_filter.mp hp).2
        by_contra hgt
        push Not at hgt
        obtain ⟨R₁, h1, R₂, h2, R₃, h3, hne12, hne13, hne23⟩ := Finset.two_lt_card.mp hgt
        have h1' := (Finset.mem_filter.mp h1).2
        have h2' := (Finset.mem_filter.mp h2).2
        have h3' := (Finset.mem_filter.mp h3).2
        rcases two_circle_inter_le_two_pts P Q hPQ R₁ R₂ R₃ h1' h2' h3' with rfl | rfl | rfl <;> contradiction
      calc ∑ p ∈ (S ×ˢ S).filter (fun pq => pq.1 ≠ pq.2),
              (S.filter (fun R => dist p.1 R = 1 ∧ dist p.2 R = 1)).card
          ≤ ∑ _p ∈ (S ×ˢ S).filter (fun pq => pq.1 ≠ pq.2), 2 := Finset.sum_le_sum hle2
        _ = 2 * ((S ×ˢ S).filter (fun pq => pq.1 ≠ pq.2)).card := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ = 2 * (n * (n - 1)) := by rw [card_prod_off_diag, ← hn]
    rw [hlhs]
    calc ∑ R ∈ S, ∑ p ∈ (S ×ˢ S).filter (fun pq => pq.1 ≠ pq.2),
            (if dist p.1 R = 1 ∧ dist p.2 R = 1 then 1 else 0)
        = ∑ p ∈ (S ×ˢ S).filter (fun pq => pq.1 ≠ pq.2),
            ∑ R ∈ S, (if dist p.1 R = 1 ∧ dist p.2 R = 1 then 1 else 0) := Finset.sum_comm
      _ = ∑ p ∈ (S ×ˢ S).filter (fun pq => pq.1 ≠ pq.2),
            (S.filter (fun R => dist p.1 R = 1 ∧ dist p.2 R = 1)).card := by
          refine Finset.sum_congr rfl (fun p _ => ?_)
          rw [Finset.card_filter]
      _ ≤ 2 * (n * (n - 1)) := hrhs
  have hreal_ineq : 2 * (e : ℝ) ^ 2 - (n : ℝ) * (e : ℝ) ≤ (n : ℝ) ^ 2 * ((n : ℝ) - 1) := by
    have hcs : (∑ R ∈ S, (deg R : ℝ)) ^ 2 ≤ (S.card : ℝ) * ∑ R ∈ S, (deg R : ℝ) ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    have hsum_deg_r : ∑ R ∈ S, (deg R : ℝ) = 2 * (e : ℝ) := by exact_mod_cast hsum_deg
    have hdouble_r : ∑ R ∈ S, ((deg R : ℝ) ^ 2 - (deg R : ℝ)) ≤ 2 * ((n : ℝ) * ((n : ℝ) - 1)) := by
      have hcast : ((∑ R ∈ S, deg R * (deg R - 1) : ℕ) : ℝ) ≤ ((2 * (n * (n - 1)) : ℕ) : ℝ) := by
        exact_mod_cast hdouble_count
      have hterm : ∀ R ∈ S, ((deg R * (deg R - 1) : ℕ) : ℝ) = (deg R : ℝ) ^ 2 - (deg R : ℝ) := by
        intro R _
        rcases Nat.eq_zero_or_pos (deg R) with h0 | hpos
        · simp [h0]
        · have h1 : 1 ≤ deg R := hpos
          push_cast [h1]
          ring
      rw [Nat.cast_sum] at hcast
      rw [Finset.sum_congr rfl hterm] at hcast
      have hn1 : 1 ≤ n := npos
      push_cast [hn1] at hcast
      exact hcast
    rw [Finset.sum_sub_distrib, hsum_deg_r] at hdouble_r
    rw [hsum_deg_r, ← hn] at hcs
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast npos
    nlinarith
  rw [hncard]
  by_contra hge
  push Not at hge
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast npos
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast npos
  have hsqrt_ge1 : 1 ≤ Real.sqrt (n : ℝ) := Real.one_le_sqrt.mpr hn_ge1
  have hrpow : (n : ℝ) ^ ((3 : ℝ) / 2) = (n : ℝ) * Real.sqrt (n : ℝ) := by
    have h32 : (3 : ℝ) / 2 = 1 + 1 / 2 := by norm_num
    rw [h32, Real.rpow_add hn_pos, Real.rpow_one, Real.sqrt_eq_rpow]
  rw [hrpow] at hge
  have hn_le_rpow : (n : ℝ) ≤ (n : ℝ) * Real.sqrt (n : ℝ) := by nlinarith
  have he_pos : (0 : ℝ) < (e : ℝ) := by nlinarith
  have h2e_sub_n : 3 * ((n : ℝ) * Real.sqrt (n : ℝ)) ≤ 2 * (e : ℝ) - (n : ℝ) := by linarith
  have hprod : 6 * ((n : ℝ) * Real.sqrt (n : ℝ)) ^ 2 ≤ (e : ℝ) * (2 * (e : ℝ) - (n : ℝ)) := by
    have hmul := mul_le_mul hge h2e_sub_n (by positivity) (by positivity)
    linarith
  have hsq_sqrt : ((n : ℝ) * Real.sqrt (n : ℝ)) ^ 2 = (n : ℝ) ^ 3 := by
    rw [mul_pow, Real.sq_sqrt hn_pos.le]
    ring
  rw [hsq_sqrt] at hprod
  nlinarith

end Thsis.Unit120
