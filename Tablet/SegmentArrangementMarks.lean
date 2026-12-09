import Tablet.Preamble
import Mathlib.Analysis.Convex.Topology

open Set

-- [TABLET NODE: SegmentArrangementMarks]
theorem SegmentArrangementMarks (F : Finset ((ℝ × ℝ) × (ℝ × ℝ))) :
    ∃ M : Finset (ℝ × ℝ), (∀ e ∈ F, e.1 ∈ M ∧ e.2 ∈ M) ∧
      ∀ e ∈ F, ∀ f ∈ F,
        segment ℝ e.1 e.2 ∩ segment ℝ f.1 f.2 = ∅ ∨
        ∃ a ∈ M, ∃ b ∈ M,
          segment ℝ e.1 e.2 ∩ segment ℝ f.1 f.2 = segment ℝ a b := by
-- BODY
  classical
  let side (e : (ℝ × ℝ) × (ℝ × ℝ)) := segment ℝ e.1 e.2
  have ends (e f) (hit : (side e ∩ side f).Nonempty) :
      ∃ a b, side e ∩ side f = segment ℝ a b := by
    let L := AffineMap.lineMap (k := ℝ) e.1 e.2
    let T := Icc (0 : ℝ) 1 ∩ L ⁻¹' side f
    have him : L '' T = side e ∩ side f := by
      rw [show side e = L '' Icc 0 1 from segment_eq_image_lineMap ..]
      exact image_inter_preimage _ _ _
    have hn : T.Nonempty := by rwa [← him, image_nonempty] at hit
    have compactSide : IsCompact (side f) := by
      change IsCompact (segment ℝ f.1 f.2)
      rw [segment_eq_image_lineMap]
      exact isCompact_Icc.image AffineMap.lineMap_continuous
    have hc : IsCompact T := isCompact_Icc.inter_right
      (compactSide.isClosed.preimage AffineMap.lineMap_continuous)
    obtain ⟨l, hl⟩ := hc.exists_isLeast hn
    obtain ⟨r, hr⟩ := hc.exists_isGreatest hn
    have cv : Convex ℝ T := (convex_Icc 0 1).inter
      ((convex_segment f.1 f.2).affine_preimage L)
    have eqT : T = segment ℝ l r := Subset.antisymm
      (fun t ht => (segment_eq_Icc (hl.2 hr.1)).symm ▸ ⟨hl.2 ht, hr.2 ht⟩)
      (cv.segment_subset hl.1 hr.1)
    exact ⟨L l, L r, by rw [← him, eqT, image_segment]⟩
  have pair (e f) : ∃ N : Finset (ℝ × ℝ), side e ∩ side f = ∅ ∨
      ∃ a ∈ N, ∃ b ∈ N, side e ∩ side f = segment ℝ a b := by
    rcases (side e ∩ side f).eq_empty_or_nonempty with h | h
    · exact ⟨∅, .inl h⟩
    · obtain ⟨a, b, hab⟩ := ends e f h
      exact ⟨{a,b}, .inr ⟨a, by simp, b, by simp, hab⟩⟩
  choose marks hm using pair
  let allMarks := F.biUnion fun e => F.biUnion (marks e)
  refine ⟨(F.image Prod.fst ∪ F.image Prod.snd) ∪ allMarks, ?_, ?_⟩
  · intro e he
    exact ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ he)),
      Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ he))⟩
  · intro e he f hf
    rcases hm e f with h | ⟨a, ha, b, hb, h⟩
    · exact .inl h
    · have incl : marks e f ⊆ allMarks := fun _ hz =>
        Finset.mem_biUnion.mpr ⟨e, he, Finset.mem_biUnion.mpr ⟨f, hf, hz⟩⟩
      exact .inr ⟨a, Finset.mem_union_right _ (incl ha),
        b, Finset.mem_union_right _ (incl hb), h⟩
