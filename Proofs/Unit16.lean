import Statements.PutnamBench.Putnam1964A3

open Set Function
open PutnamBench

namespace Thsis.Unit16

/-- Unit 16: PutnamBench.putnam_1964_a3 (Putnam 1964 A3). Prove exactly this statement; do not change it. -/
private def cubeSum : List ℝ → ℝ
  | u :: v :: rest => (v - u) ^ 3 + cubeSum (v :: rest)
  | _ => 0

private def lenSum : List ℝ → ℝ
  | u :: v :: rest => (v - u) + lenSum (v :: rest)
  | _ => 0

private def maxGap : List ℝ → ℝ
  | u :: v :: rest => max (v - u) (maxGap (v :: rest))
  | _ => 0

private noncomputable def insertSorted (p : ℝ) : List ℝ → List ℝ
  | [] => [p]
  | u :: rest => if p ≤ u then p :: u :: rest else u :: insertSorted p rest

private lemma cubeSum_nonneg : ∀ {l : List ℝ}, l.Pairwise (· < ·) → 0 ≤ cubeSum l
  | [], _ => le_rfl
  | [_], _ => le_rfl
  | u :: v :: rest, h => by
    have huv : u < v := (List.pairwise_cons.mp h).1 v (by simp)
    have htail : (v :: rest).Pairwise (· < ·) := (List.pairwise_cons.mp h).2
    have h1 : 0 ≤ (v - u) ^ 3 := pow_nonneg (sub_nonneg.mpr huv.le) 3
    have h2 : 0 ≤ cubeSum (v :: rest) := cubeSum_nonneg htail
    simp only [cubeSum]
    linarith

private lemma lenSum_nonneg : ∀ {l : List ℝ}, l.Pairwise (· < ·) → 0 ≤ lenSum l
  | [], _ => le_rfl
  | [_], _ => le_rfl
  | u :: v :: rest, h => by
    have huv : u < v := (List.pairwise_cons.mp h).1 v (by simp)
    have htail : (v :: rest).Pairwise (· < ·) := (List.pairwise_cons.mp h).2
    have h2 : 0 ≤ lenSum (v :: rest) := lenSum_nonneg htail
    simp only [lenSum]
    linarith

private lemma maxGap_nonneg : ∀ {l : List ℝ}, l.Pairwise (· < ·) → 0 ≤ maxGap l
  | [], _ => le_rfl
  | [_], _ => le_rfl
  | u :: v :: rest, h => by
    have huv : u < v := (List.pairwise_cons.mp h).1 v (by simp)
    simp only [maxGap]
    exact le_max_of_le_left (sub_nonneg.mpr huv.le)

private lemma lenSum_eq : ∀ (a : ℝ) (rest : List ℝ),
    lenSum (a :: rest) = (a :: rest).getLast (List.cons_ne_nil _ _) - a
  | a, [] => by simp [lenSum]
  | a, b :: rest => by
    have ih := lenSum_eq b rest
    simp only [lenSum, List.getLast_cons (List.cons_ne_nil b rest)] at ih ⊢
    linarith

private lemma cubeSum_le : ∀ {l : List ℝ}, l.Pairwise (· < ·) →
    cubeSum l ≤ (maxGap l) ^ 2 * lenSum l
  | [], _ => by simp [cubeSum, lenSum]
  | [_], _ => by simp [cubeSum, lenSum]
  | u :: v :: rest, h => by
    have huv : u < v := (List.pairwise_cons.mp h).1 v (by simp)
    have htail : (v :: rest).Pairwise (· < ·) := (List.pairwise_cons.mp h).2
    have ih := cubeSum_le htail
    have hlen : 0 ≤ lenSum (v :: rest) := lenSum_nonneg htail
    have hmg_tail : 0 ≤ maxGap (v :: rest) := maxGap_nonneg htail
    have hvu : 0 ≤ v - u := sub_nonneg.mpr huv.le
    set M := max (v - u) (maxGap (v :: rest))
    have hvu_le : v - u ≤ M := le_max_left _ _
    have hmg_le : maxGap (v :: rest) ≤ M := le_max_right _ _
    have hM0 : 0 ≤ M := hvu.trans hvu_le
    have h1 : (v - u) ^ 3 ≤ M ^ 2 * (v - u) := by
      have : (v - u) ^ 2 ≤ M ^ 2 := by nlinarith
      nlinarith
    have h2 : (maxGap (v :: rest)) ^ 2 * lenSum (v :: rest) ≤ M ^ 2 * lenSum (v :: rest) := by
      have : (maxGap (v :: rest)) ^ 2 ≤ M ^ 2 := by nlinarith
      nlinarith
    simp only [cubeSum, lenSum, maxGap]
    nlinarith

private lemma insertSorted_perm (p : ℝ) : ∀ l : List ℝ, (insertSorted p l).Perm (p :: l)
  | [] => List.Perm.refl _
  | u :: rest => by
    simp only [insertSorted]
    split_ifs
    · exact List.Perm.refl _
    · exact ((insertSorted_perm p rest).cons u).trans (List.Perm.swap p u rest)

private lemma insertSorted_pairwise {p : ℝ} : ∀ {l : List ℝ},
    l.Pairwise (· < ·) → p ∉ l → (insertSorted p l).Pairwise (· < ·)
  | [], _, _ => List.pairwise_singleton _ _
  | u :: rest, hl, hp => by
    have hp_ne : p ≠ u := fun h => hp (by simp [h])
    have hp_rest : p ∉ rest := fun h => hp (by simp [h])
    simp only [insertSorted]
    split_ifs with hle
    · have hpu : p < u := lt_of_le_of_ne hle hp_ne
      rw [List.pairwise_cons]
      refine ⟨fun q hq => ?_, hl⟩
      rcases List.mem_cons.mp hq with rfl | hq_rest
      · exact hpu
      · exact hpu.trans ((List.pairwise_cons.mp hl).1 q hq_rest)
    · have hup : u < p := lt_of_not_ge hle
      have htail := (List.pairwise_cons.mp hl).2
      rw [List.pairwise_cons]
      refine ⟨fun q hq => ?_, insertSorted_pairwise htail hp_rest⟩
      have hq_mem : q ∈ p :: rest := (insertSorted_perm p rest).subset hq
      rcases List.mem_cons.mp hq_mem with rfl | hq_rest
      · exact hup
      · exact (List.pairwise_cons.mp hl).1 q hq_rest

private lemma cubeSum_insertSorted {p : ℝ} : ∀ {l : List ℝ} (hl : l.Pairwise (· < ·))
    (hp : p ∉ l) (hne : l ≠ []) (hhead : l.head hne < p) (hlast : p < l.getLast hne),
    ∃ u ∈ l, ∃ v ∈ l, u < p ∧ p < v ∧
      (∀ q ∈ l, q < p → q ≤ u) ∧ (∀ q ∈ l, p < q → v ≤ q) ∧
      cubeSum l - cubeSum (insertSorted p l) = (v - u) ^ 3 - ((p - u) ^ 3 + (v - p) ^ 3)
  | [], _, _, hne, _, _ => absurd rfl hne
  | [a], _, _, _, hhead, hlast => by
    simp only [List.head_cons, List.getLast_singleton] at hhead hlast
    linarith
  | a :: b :: rest, hl, hp, _, hhead, hlast => by
    simp only [List.head_cons] at hhead
    have htail : (b :: rest).Pairwise (· < ·) := (List.pairwise_cons.mp hl).2
    have hp_rest : p ∉ b :: rest := fun h => hp (List.mem_cons_of_mem a h)
    have hnot_le : ¬ p ≤ a := not_le.mpr hhead
    by_cases hpb : p < b
    · refine ⟨a, by simp, b, by simp, hhead, hpb, ?_, ?_, ?_⟩
      · intro q hq hqp
        rcases List.mem_cons.mp hq with rfl | hq_rest
        · exact le_rfl
        · exfalso
          rcases List.mem_cons.mp hq_rest with rfl | hq_r
          · linarith
          · have hbq : b < q := (List.pairwise_cons.mp htail).1 q hq_r
            linarith
      · intro q hq hpq
        rcases List.mem_cons.mp hq with rfl | hq_rest
        · linarith
        · rcases List.mem_cons.mp hq_rest with rfl | hq_r
          · exact le_rfl
          · exact ((List.pairwise_cons.mp htail).1 q hq_r).le
      · have h_ins : insertSorted p (a :: b :: rest) = a :: p :: b :: rest := by
          simp [insertSorted, hnot_le, hpb.le]
        rw [h_ins]
        simp only [cubeSum]
        ring
    · have hp_ne_b : p ≠ b := fun h => hp_rest (by simp [h])
      have hbp : b < p := lt_of_le_of_ne (not_lt.mp hpb) hp_ne_b.symm
      have hlast' : p < (b :: rest).getLast (List.cons_ne_nil b rest) := by
        simpa [List.getLast_cons (List.cons_ne_nil b rest)] using hlast
      obtain ⟨u, hu_mem, v, hv_mem, hup, hpv, hle_u, hge_v, hdiff⟩ :=
        cubeSum_insertSorted htail hp_rest (List.cons_ne_nil b rest) hbp hlast'
      refine ⟨u, List.mem_cons_of_mem a hu_mem, v, List.mem_cons_of_mem a hv_mem, hup, hpv, ?_, ?_, ?_⟩
      · intro q hq hqp
        rcases List.mem_cons.mp hq with hq_eq | hq_rest
        · have hab : a < b := (List.pairwise_cons.mp hl).1 b (by simp)
          rw [hq_eq]
          exact hab.le.trans (hle_u b (by simp) hbp)
        · exact hle_u q hq_rest hqp
      · intro q hq hpq
        rcases List.mem_cons.mp hq with hq_eq | hq_rest
        · rw [hq_eq]; linarith
        · exact hge_v q hq_rest hpq
      · have h_ins : insertSorted p (a :: b :: rest) = a :: insertSorted p (b :: rest) := by
          simp [insertSorted, hnot_le]
        rw [h_ins]
        have h_head_ins : ∃ t, insertSorted p (b :: rest) = b :: t := by
          simp [insertSorted, not_le.mpr hbp]
        rcases h_head_ins with ⟨t, ht⟩
        rw [ht]
        have hdiff' : cubeSum (b :: rest) - cubeSum (b :: t) =
            (v - u) ^ 3 - ((p - u) ^ 3 + (v - p) ^ 3) := by
          simpa [ht] using hdiff
        simp only [cubeSum]
        linarith

private lemma maxGap_gt_exists {c : ℝ} (hc : 0 ≤ c) : ∀ {l : List ℝ},
    l.Pairwise (· < ·) → c < maxGap l →
    ∃ u ∈ l, ∃ v ∈ l, u < v ∧ c < v - u ∧ ∀ q ∈ l, ¬ (u < q ∧ q < v)
  | [], _, h => by simp [maxGap] at h; linarith
  | [_], _, h => by simp [maxGap] at h; linarith
  | u :: v :: rest, hl, h => by
    have htail : (v :: rest).Pairwise (· < ·) := (List.pairwise_cons.mp hl).2
    simp only [maxGap, lt_max_iff] at h
    rcases h with huv_gt | htail_gt
    · have huv : u < v := (List.pairwise_cons.mp hl).1 v (by simp)
      refine ⟨u, by simp, v, by simp, huv, huv_gt, ?_⟩
      intro q hq ⟨huq, hqv⟩
      rcases List.mem_cons.mp hq with rfl | hq_rest
      · linarith
      · rcases List.mem_cons.mp hq_rest with rfl | hq_r
        · linarith
        · have hvq : v < q := (List.pairwise_cons.mp htail).1 q hq_r
          linarith
    · obtain ⟨u', hu', v', hv', hu'v', hdiff, hno⟩ := maxGap_gt_exists hc htail htail_gt
      refine ⟨u', List.mem_cons_of_mem u hu', v', List.mem_cons_of_mem u hv', hu'v', hdiff, ?_⟩
      intro q hq hbetween
      rcases List.mem_cons.mp hq with hq_eq | hq_rest
      · have hu_lt : u < u' := (List.pairwise_cons.mp hl).1 u' hu'
        rw [hq_eq] at hbetween
        linarith
      · exact hno q hq_rest hbetween

private lemma eq_of_perm_of_pairwise_lt : ∀ {l1 l2 : List ℝ},
    l1.Pairwise (· < ·) → l2.Pairwise (· < ·) → l1.Perm l2 → l1 = l2
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, hperm => by have := hperm.length_eq; simp at this
  | _ :: _, [], _, _, hperm => by have := hperm.length_eq; simp at this
  | a :: t1, b :: t2, h1, h2, hperm => by
    have ha_mem : a ∈ b :: t2 := hperm.subset (by simp)
    have hb_mem : b ∈ a :: t1 := hperm.symm.subset (by simp)
    have hba : b ≤ a := by
      rcases List.mem_cons.mp ha_mem with rfl | hat2
      · exact le_rfl
      · exact ((List.pairwise_cons.mp h2).1 a hat2).le
    have hab : a ≤ b := by
      rcases List.mem_cons.mp hb_mem with rfl | hbt1
      · exact le_rfl
      · exact ((List.pairwise_cons.mp h1).1 b hbt1).le
    have heq : a = b := le_antisymm hab hba
    subst heq
    congr 1
    exact eq_of_perm_of_pairwise_lt (List.pairwise_cons.mp h1).2
      (List.pairwise_cons.mp h2).2 (hperm.cons_inv)

private lemma pairwise_le_getLast : ∀ {l : List ℝ} (hl : l.Pairwise (· < ·))
    (hne : l ≠ []) {q : ℝ}, q ∈ l → q ≤ l.getLast hne
  | [], _, hne, _, _ => absurd rfl hne
  | [a], _, _, q, hq => by simp only [List.mem_singleton] at hq; simp [hq]
  | a :: b :: rest, hl, _, q, hq => by
    have htail := (List.pairwise_cons.mp hl).2
    rw [List.getLast_cons (List.cons_ne_nil b rest)]
    rcases List.mem_cons.mp hq with hq_eq | hq_rest
    · have hab : a < b := (List.pairwise_cons.mp hl).1 b (by simp)
      rw [hq_eq]
      exact hab.le.trans (pairwise_le_getLast htail (List.cons_ne_nil b rest) (by simp))
    · exact pairwise_le_getLast htail (List.cons_ne_nil b rest) hq_rest

private lemma pairwise_head_le : ∀ {l : List ℝ} (hl : l.Pairwise (· < ·))
    (hne : l ≠ []) {q : ℝ}, q ∈ l → l.head hne ≤ q
  | [], _, hne, _, _ => absurd rfl hne
  | a :: rest, hl, _, q, hq => by
    rw [List.head_cons]
    rcases List.mem_cons.mp hq with rfl | hq_rest
    · exact le_rfl
    · exact ((List.pairwise_cons.mp hl).1 q hq_rest).le

private lemma pairwise_lt_of_le_nodup : ∀ {l : List ℝ},
    l.Pairwise (· ≤ ·) → l.Nodup → l.Pairwise (· < ·)
  | [], _, _ => List.Pairwise.nil
  | a :: t, hle, hnd => by
    rw [List.pairwise_cons] at hle ⊢
    rw [List.nodup_cons] at hnd
    exact ⟨fun b hb => lt_of_le_of_ne (hle.1 b hb) (fun h => hnd.1 (h ▸ hb)),
      pairwise_lt_of_le_nodup hle.2 hnd.2⟩

/-- Unit 16: PutnamBench.putnam_1964_a3 (Putnam 1964 A3). Prove exactly this statement; do not change it. -/
theorem proof (x a b : ℕ → ℝ)
(hxdense : range x ⊆ Ioo 0 1 ∧ closure (range x) ⊇ Ioo 0 1)
(hxinj : Injective x)
(ha : a = fun n ↦ x n - sSup ({0} ∪ {p : ℝ | p < x n ∧ ∃ i < n, p = x i}))
(hb : b = fun n ↦ sInf ({1} ∪ {p : ℝ | p > x n ∧ ∃ i < n, p = x i}) - x n)
: (∑' n : ℕ, a n * b n * (a n + b n) = 1 / 3) := by
  let pts : ℕ → Finset ℝ := fun N => insert 0 (insert 1 ((Finset.range N).image x))
  let L : ℕ → List ℝ := fun N => (pts N).sort (· ≤ ·)
  have hL_pw : ∀ N, (L N).Pairwise (· < ·) := fun N =>
    pairwise_lt_of_le_nodup ((pts N).pairwise_sort (· ≤ ·)) ((pts N).sort_nodup (· ≤ ·))
  have hL_mem : ∀ N q, q ∈ L N ↔ q ∈ pts N := fun N q => (pts N).mem_sort (· ≤ ·)
  have hL_bounds : ∀ N q, q ∈ L N → 0 ≤ q ∧ q ≤ 1 := by
    intro N q hq
    rw [hL_mem] at hq
    rcases Finset.mem_insert.mp hq with rfl | hq1
    · exact ⟨le_rfl, zero_le_one⟩
    · rcases Finset.mem_insert.mp hq1 with rfl | hq2
      · exact ⟨zero_le_one, le_rfl⟩
      · rcases Finset.mem_image.mp hq2 with ⟨i, _, rfl⟩
        have hxi := hxdense.1 (mem_range_self i)
        exact ⟨hxi.1.le, hxi.2.le⟩
  have hL_ne : ∀ N, L N ≠ [] := by
    intro N h
    have : (0 : ℝ) ∈ L N := (hL_mem N 0).mpr (Finset.mem_insert_self 0 _)
    rw [h] at this
    simp at this
  have hL_head : ∀ N, (L N).head (hL_ne N) = 0 := by
    intro N
    have h0_mem : (0 : ℝ) ∈ L N := (hL_mem N 0).mpr (Finset.mem_insert_self 0 _)
    have h_le : (L N).head (hL_ne N) ≤ 0 :=
      pairwise_head_le (hL_pw N) (hL_ne N) h0_mem
    have h_ge : 0 ≤ (L N).head (hL_ne N) :=
      (hL_bounds N _ (List.head_mem (hL_ne N))).1
    linarith
  have hL_last : ∀ N, (L N).getLast (hL_ne N) = 1 := by
    intro N
    have h1_mem : (1 : ℝ) ∈ L N :=
      (hL_mem N 1).mpr (Finset.mem_insert_of_mem (Finset.mem_insert_self 1 _))
    have h_le : (L N).getLast (hL_ne N) ≤ 1 :=
      (hL_bounds N _ (List.getLast_mem (hL_ne N))).2
    have h_ge : 1 ≤ (L N).getLast (hL_ne N) :=
      pairwise_le_getLast (hL_pw N) (hL_ne N) h1_mem
    linarith
  have h_lenSum : ∀ N, lenSum (L N) = 1 := by
    intro N
    rcases hL_eq : L N with _ | ⟨hd, tl⟩
    · exact absurd hL_eq (hL_ne N)
    · have h1 := lenSum_eq hd tl
      have hhead : hd = 0 := by simpa [hL_eq] using hL_head N
      have hlast : (0 :: tl).getLast (List.cons_ne_nil 0 tl) = 1 := by
        simpa [hL_eq, hhead] using hL_last N
      rw [h1, hhead, hlast]
      norm_num
  have hx_not_mem : ∀ n, x n ∉ L n := by
    intro n hx
    rw [hL_mem] at hx
    have hxn := hxdense.1 (mem_range_self n)
    rcases Finset.mem_insert.mp hx with h0 | hx1
    · linarith [hxn.1]
    · rcases Finset.mem_insert.mp hx1 with h1 | hx2
      · linarith [hxn.2]
      · rcases Finset.mem_image.mp hx2 with ⟨i, hi, heq⟩
        rw [Finset.mem_range] at hi
        have := hxinj heq
        omega
  have hL_succ : ∀ n, L (n + 1) = insertSorted (x n) (L n) := by
    intro n
    apply eq_of_perm_of_pairwise_lt (hL_pw (n + 1)) (insertSorted_pairwise (hL_pw n) (hx_not_mem n))
    have hperm1 : (L (n + 1)).Perm (insert (x n) (pts n)).toList := by
      have : pts (n + 1) = insert (x n) (pts n) := by
        ext q
        simp only [pts, Finset.mem_insert, Finset.mem_image, Finset.mem_range]
        constructor
        · rintro (rfl | rfl | ⟨i, hi, rfl⟩)
          · right; left; rfl
          · right; right; left; rfl
          · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
            · right; right; right; exact ⟨i, hi', rfl⟩
            · left; rfl
        · rintro (rfl | rfl | rfl | ⟨i, hi, rfl⟩)
          · right; right; exact ⟨n, Nat.lt_succ_self n, rfl⟩
          · left; rfl
          · right; left; rfl
          · right; right; exact ⟨i, Nat.lt_succ_of_lt hi, rfl⟩
      rw [show L (n + 1) = (pts (n + 1)).sort (· ≤ ·) from rfl, this]
      exact (insert (x n) (pts n)).sort_perm_toList (· ≤ ·)
    have hperm2 : (insertSorted (x n) (L n)).Perm (insert (x n) (pts n)).toList := by
      refine (insertSorted_perm (x n) (L n)).trans ?_
      have hx_pts : x n ∉ pts n := fun h => hx_not_mem n ((hL_mem n (x n)).mpr h)
      have hperm_pts : (L n).Perm (pts n).toList := (pts n).sort_perm_toList (· ≤ ·)
      exact (hperm_pts.cons (x n)).trans (Finset.toList_insert hx_pts).symm
    exact hperm1.trans hperm2.symm
  have h_step : ∀ n, 0 ≤ a n ∧ 0 ≤ b n ∧
      cubeSum (L n) - cubeSum (L (n + 1)) = 3 * (a n * b n * (a n + b n)) := by
    intro n
    have hxn := hxdense.1 (mem_range_self n)
    have hhead : (L n).head (hL_ne n) < x n := by rw [hL_head]; exact hxn.1
    have hlast : x n < (L n).getLast (hL_ne n) := by rw [hL_last]; exact hxn.2
    obtain ⟨u, hu_mem, v, hv_mem, hup, hpv, hle_u, hge_v, hdiff⟩ :=
      cubeSum_insertSorted (hL_pw n) (hx_not_mem n) (hL_ne n) hhead hlast
    have h_sup : sSup ({0} ∪ {p : ℝ | p < x n ∧ ∃ i < n, p = x i}) = u := by
      apply le_antisymm
      · apply csSup_le
        · exact ⟨0, Or.inl rfl⟩
        · intro q hq
          apply hle_u q ((hL_mem n q).mpr _)
          · rcases hq with rfl | ⟨hq_lt, _⟩
            · exact hxn.1
            · exact hq_lt
          · rcases hq with rfl | ⟨_, i, hi, rfl⟩
            · exact Finset.mem_insert_self 0 _
            · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩))
      · apply le_csSup
        · refine ⟨x n, fun q hq => ?_⟩
          rcases hq with rfl | ⟨hq_lt, _⟩
          · exact hxn.1.le
          · exact hq_lt.le
        · rw [hL_mem] at hu_mem
          rcases Finset.mem_insert.mp hu_mem with rfl | hu1
          · exact Or.inl rfl
          · rcases Finset.mem_insert.mp hu1 with rfl | hu2
            · exfalso; linarith [hxn.2]
            · rcases Finset.mem_image.mp hu2 with ⟨i, hi, rfl⟩
              exact Or.inr ⟨hup, i, Finset.mem_range.mp hi, rfl⟩
    have h_inf : sInf ({1} ∪ {p : ℝ | p > x n ∧ ∃ i < n, p = x i}) = v := by
      apply le_antisymm
      · apply csInf_le
        · refine ⟨x n, fun q hq => ?_⟩
          rcases hq with rfl | ⟨hq_gt, _⟩
          · exact hxn.2.le
          · exact hq_gt.le
        · rw [hL_mem] at hv_mem
          rcases Finset.mem_insert.mp hv_mem with rfl | hv1
          · exfalso; linarith [hxn.1]
          · rcases Finset.mem_insert.mp hv1 with rfl | hv2
            · exact Or.inl rfl
            · rcases Finset.mem_image.mp hv2 with ⟨i, hi, rfl⟩
              exact Or.inr ⟨hpv, i, Finset.mem_range.mp hi, rfl⟩
      · apply le_csInf
        · exact ⟨1, Or.inl rfl⟩
        · intro q hq
          apply hge_v q ((hL_mem n q).mpr _)
          · rcases hq with rfl | ⟨hq_gt, _⟩
            · exact hxn.2
            · exact hq_gt
          · rcases hq with rfl | ⟨_, i, hi, rfl⟩
            · exact Finset.mem_insert_of_mem (Finset.mem_insert_self 1 _)
            · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩))
    have ha_eq : a n = x n - u := by rw [ha]; dsimp only; rw [h_sup]
    have hb_eq : b n = v - x n := by rw [hb]; dsimp only; rw [h_inf]
    refine ⟨by linarith, by linarith, ?_⟩
    rw [hL_succ n, hdiff, ha_eq, hb_eq]
    ring
  have hL0 : cubeSum (L 0) = 1 := by
    have h_pts0 : pts 0 = {0, 1} := by simp [pts]
    have hL0_eq : L 0 = [0, 1] := by
      apply eq_of_perm_of_pairwise_lt (hL_pw 0) (by simp)
      refine ((pts 0).sort_perm_toList (· ≤ ·)).trans ?_
      rw [h_pts0]
      have h01 : (0 : ℝ) ∉ ({1} : Finset ℝ) := by simp
      refine (Finset.toList_insert h01).trans ?_
      simp
    rw [hL0_eq]
    simp [cubeSum]
  have h_part : ∀ N, ∑ n ∈ Finset.range N, a n * b n * (a n + b n) = (1 - cubeSum (L N)) / 3 := by
    intro N
    induction N with
    | zero => simp [hL0]
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      have hst := (h_step N).2.2
      linarith
  have h_nonneg : ∀ n, 0 ≤ a n * b n * (a n + b n) := by
    intro n
    have ⟨ha0, hb0, _⟩ := h_step n
    positivity
  have h_maxGap_tendsto : Filter.Tendsto (fun N => maxGap (L N)) Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt (by linarith : 0 < ε / 2)
    have hK_pos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
    have h_choose : ∀ j ∈ Finset.range (K + 1),
        ∃ i, x i ∈ Ioo ((j : ℝ) / ((K : ℝ) + 1)) (((j : ℝ) + 1) / ((K : ℝ) + 1)) := by
      intro j hj
      rw [Finset.mem_range] at hj
      have hj_lt : (j : ℝ) / ((K : ℝ) + 1) < ((j : ℝ) + 1) / ((K : ℝ) + 1) := by
        apply div_lt_div_of_pos_right _ hK_pos
        linarith
      have h_ne : (Ioo ((j : ℝ) / ((K : ℝ) + 1)) (((j : ℝ) + 1) / ((K : ℝ) + 1))).Nonempty :=
        ⟨((j : ℝ) + 1 / 2) / ((K : ℝ) + 1), by
          constructor <;> apply div_lt_div_of_pos_right _ hK_pos <;> linarith⟩
      have h_sub : Ioo ((j : ℝ) / ((K : ℝ) + 1)) (((j : ℝ) + 1) / ((K : ℝ) + 1)) ⊆ Ioo 0 1 := by
        intro y hy
        constructor
        · have : (0 : ℝ) ≤ (j : ℝ) / ((K : ℝ) + 1) := by positivity
          linarith [hy.1]
        · have : ((j : ℝ) + 1) / ((K : ℝ) + 1) ≤ 1 := by
            rw [div_le_one hK_pos]
            exact_mod_cast hj
          linarith [hy.2]
      rcases h_ne with ⟨y, hy⟩
      have hy_cl : y ∈ closure (range x) := hxdense.2 (h_sub hy)
      rcases Metric.mem_closure_iff.mp hy_cl
        (min (y - (j : ℝ) / ((K : ℝ) + 1)) (((j : ℝ) + 1) / ((K : ℝ) + 1) - y))
        (lt_min (sub_pos.mpr hy.1) (sub_pos.mpr hy.2)) with ⟨_, ⟨i, rfl⟩, hdist⟩
      rw [Real.dist_eq, abs_lt] at hdist
      have hml := min_le_left (y - (j : ℝ) / ((K : ℝ) + 1)) (((j : ℝ) + 1) / ((K : ℝ) + 1) - y)
      have hmr := min_le_right (y - (j : ℝ) / ((K : ℝ) + 1)) (((j : ℝ) + 1) / ((K : ℝ) + 1) - y)
      exact ⟨i, by linarith [hdist.2], by linarith [hdist.1]⟩
    choose idx hidx using fun j (hj : j ∈ Finset.range (K + 1)) => h_choose j hj
    let N0 := (Finset.range (K + 1)).sup (fun j => if hj : j ∈ Finset.range (K + 1) then idx j hj + 1 else 0)
    refine ⟨N0, fun N hN => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (maxGap_nonneg (hL_pw N))]
    by_contra h_not
    have h_ge : ε ≤ maxGap (L N) := not_lt.mp h_not
    have h2K : 2 / ((K : ℝ) + 1) = 2 * (1 / ((K : ℝ) + 1)) := by ring
    have h_gt : 2 / ((K : ℝ) + 1) < maxGap (L N) := by
      have : 1 / ((K : ℝ) + 1) < ε / 2 := hK
      linarith
    obtain ⟨u, hu_mem, v, hv_mem, huv, hvu_gt, hno⟩ :=
      maxGap_gt_exists (by positivity) (hL_pw N) h_gt
    have hu0 : 0 ≤ u := (hL_bounds N u hu_mem).1
    have hv1 : v ≤ 1 := (hL_bounds N v hv_mem).2
    let j : ℕ := Nat.floor (u * ((K : ℝ) + 1)) + 1
    have hj_gt : u < (j : ℝ) / ((K : ℝ) + 1) := by
      rw [lt_div_iff₀ hK_pos]
      push_cast [j]
      exact Nat.lt_floor_add_one _
    have hj_le : (j : ℝ) / ((K : ℝ) + 1) ≤ u + 1 / ((K : ℝ) + 1) := by
      rw [div_le_iff₀ hK_pos]
      push_cast [j]
      have := Nat.floor_le (by positivity : 0 ≤ u * ((K : ℝ) + 1))
      linarith [mul_comm u ((K : ℝ) + 1), div_mul_cancel₀ (1 : ℝ) hK_pos.ne']
    have hj1_lt : ((j : ℝ) + 1) / ((K : ℝ) + 1) < v := by
      have h1 : ((j : ℝ) + 1) / ((K : ℝ) + 1) = (j : ℝ) / ((K : ℝ) + 1) + 1 / ((K : ℝ) + 1) := by ring
      have h2 : 2 / ((K : ℝ) + 1) = 1 / ((K : ℝ) + 1) + 1 / ((K : ℝ) + 1) := by ring
      linarith
    have hj_lt_K : j < K + 1 := by
      have h1 : ((j : ℝ) + 1) / ((K : ℝ) + 1) < 1 := lt_of_lt_of_le hj1_lt hv1
      rw [div_lt_one hK_pos] at h1
      exact_mod_cast (by linarith : (j : ℝ) < (K : ℝ) + 1)
    have hj_mem : j ∈ Finset.range (K + 1) := Finset.mem_range.mpr hj_lt_K
    have hxi_between := hidx j hj_mem
    have hxi_in_L : x (idx j hj_mem) ∈ L N := by
      rw [hL_mem]
      apply Finset.mem_insert_of_mem
      apply Finset.mem_insert_of_mem
      apply Finset.mem_image.mpr
      refine ⟨idx j hj_mem, Finset.mem_range.mpr ?_, rfl⟩
      have h_sup_le : idx j hj_mem + 1 ≤ N0 := by
        have hsup : (if hj : j ∈ Finset.range (K + 1) then idx j hj + 1 else 0) ≤ N0 :=
          Finset.le_sup (f := fun j => if hj : j ∈ Finset.range (K + 1) then idx j hj + 1 else 0) hj_mem
        rw [dif_pos hj_mem] at hsup
        exact hsup
      omega
    exact hno (x (idx j hj_mem)) hxi_in_L ⟨hj_gt.trans hxi_between.1, hxi_between.2.trans hj1_lt⟩
  have h_cubeSum_tendsto : Filter.Tendsto (fun N => cubeSum (L N)) Filter.atTop (nhds 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    · have : Filter.Tendsto (fun N => (maxGap (L N)) ^ 2) Filter.atTop (nhds (0 ^ 2)) :=
        h_maxGap_tendsto.pow 2
      simpa using this
    · intro N; exact cubeSum_nonneg (hL_pw N)
    · intro N
      have hle := cubeSum_le (hL_pw N)
      rwa [h_lenSum N, mul_one] at hle
  have h_sum_tendsto : Filter.Tendsto (fun N => ∑ n ∈ Finset.range N, a n * b n * (a n + b n))
      Filter.atTop (nhds (1 / 3)) := by
    have h_eq : (fun N => ∑ n ∈ Finset.range N, a n * b n * (a n + b n)) =
        fun N => (1 - cubeSum (L N)) / 3 := funext h_part
    rw [h_eq]
    have := ((tendsto_const_nhds (x := (1 : ℝ))).sub h_cubeSum_tendsto).div_const 3
    simpa using this
  exact (hasSum_iff_tendsto_nat_of_nonneg h_nonneg (1 / 3)).mpr h_sum_tendsto |>.tsum_eq

end Thsis.Unit16

