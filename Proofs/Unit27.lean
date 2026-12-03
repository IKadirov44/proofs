import Statements.PutnamBench.Putnam1965A4

open EuclideanGeometry Topology Filter Complex
open PutnamBench

namespace Thsis.Unit27

/-- Unit 27: PutnamBench.putnam_1965_a4 (Putnam 1965 A4). Prove exactly this statement; do not change it. -/
theorem proof {G B : Type*}
[Fintype G] [Nonempty G]
[Fintype B] [Nonempty B]
(dances : G → B → Prop)
(h : (¬∃ b : B, ∀ g : G, dances g b) ∧ ∀ g : G, ∃ b : B, dances g b)
: ∃ g h : G, ∃ b c : B, dances g b ∧ dances h c ∧ ¬dances h b ∧ ¬dances g c := by
  classical
  let deg : B → ℕ := fun b => (Finset.univ.filter (fun g : G => dances g b)).card
  obtain ⟨b, _, hb_max⟩ := Finset.exists_max_image (Finset.univ : Finset B) deg Finset.univ_nonempty
  have hnotall : ¬∀ g : G, dances g b := fun hall => h.1 ⟨b, hall⟩
  push Not at hnotall
  rcases hnotall with ⟨h_girl, hnhb⟩
  rcases h.2 h_girl with ⟨c, hhc⟩
  have hnot_sub : ¬(Finset.univ.filter (fun g : G => dances g b) ⊆ Finset.univ.filter (fun g : G => dances g c)) := by
    intro hsub
    have hssub : Finset.univ.filter (fun g : G => dances g b) ⊂ Finset.univ.filter (fun g : G => dances g c) := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨hsub, ?_⟩
      intro heq
      have hmem : h_girl ∈ Finset.univ.filter (fun g : G => dances g c) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhc⟩
      rw [← heq] at hmem
      exact hnhb (Finset.mem_filter.mp hmem).2
    have hlt : deg b < deg c := Finset.card_lt_card hssub
    have hle : deg c ≤ deg b := hb_max c (Finset.mem_univ c)
    omega
  rw [Finset.not_subset] at hnot_sub
  rcases hnot_sub with ⟨g_girl, hgb_mem, hgc_not⟩
  have hgb : dances g_girl b := (Finset.mem_filter.mp hgb_mem).2
  have hngc : ¬dances g_girl c := fun hgc => hgc_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgc⟩)
  exact ⟨g_girl, h_girl, b, c, hgb, hhc, hnhb, hngc⟩

end Thsis.Unit27

