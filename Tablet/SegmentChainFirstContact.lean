import Tablet.Preamble
import Mathlib.Analysis.Convex.Visible

open Set

-- [TABLET NODE: SegmentChainFirstContact]
theorem SegmentChainFirstContact {U D : Set (ℝ × ℝ)} (hD : IsClosed D)
    {x y : ℝ × ℝ} (hx : x ∉ D) (hy : y ∈ D)
    (h : Relation.ReflTransGen (fun p q => segment ℝ p q ⊆ U) x y) :
    ∃ c ∈ U ∩ frontier D, Relation.ReflTransGen
      (fun p q => segment ℝ p q ⊆ U ∩ {z | z ∈ D → z = c}) x c := by
-- BODY
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact (hx hy).elim
  | @head p q hpq _ ih =>
    by_cases hit : (segment ℝ p q ∩ D).Nonempty
    · obtain ⟨w, hw, hwD⟩ := hit
      obtain ⟨c, hc, hpcw, hvis⟩ := hD.exists_wbtw_isVisible hwD p
      have sub : segment ℝ p w ⊆ segment ℝ p q :=
        (convex_segment p q).segment_subset (left_mem_segment ..) hw
      have sub' : segment ℝ p c ⊆ segment ℝ p q :=
        ((convex_segment p w).segment_subset (left_mem_segment ..) hpcw.mem_segment).trans sub
      refine ⟨c, ⟨hpq (sub hpcw.mem_segment), ?_⟩, .single ?_⟩
      · rw [frontier, hD.closure_eq]
        exact ⟨hc, fun hi => hx ((hvis.eq_of_mem_interior hi).symm ▸ hc)⟩
      · intro z hz
        refine ⟨hpq (sub' hz), fun hzD => ?_⟩
        by_contra hzc
        exact hvis hzD ⟨mem_segment_iff_wbtw.mp hz, ne_of_mem_of_not_mem hzD hx, hzc⟩
    · have misses : ∀ z ∈ segment ℝ p q, z ∉ D :=
        fun z hz hzD => hit ⟨z, hz, hzD⟩
      obtain ⟨c, hc, hqc⟩ := ih (misses q (right_mem_segment ..))
      exact ⟨c, hc, hqc.head fun z hz => ⟨hpq hz, fun hzD => (misses z hz hzD).elim⟩⟩
