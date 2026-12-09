import Tablet.SegmentArrangementMarks
import Tablet.MarkedIntervalCoversPiece

open Set

-- [TABLET NODE: SegmentArrangementSubdivision]
theorem SegmentArrangementSubdivision (F : Finset ((ℝ × ℝ) × (ℝ × ℝ))) :
    ∃ H : SimpleGraph (ℝ × ℝ), H.support.Finite ∧
      (∀ p q, H.Adj p q → ∃ e ∈ F, segment ℝ p q ⊆ segment ℝ e.1 e.2) ∧
      (∀ e ∈ F, Relation.ReflTransGen
        (fun p q => H.Adj p q ∧ segment ℝ p q ⊆ segment ℝ e.1 e.2) e.1 e.2) ∧
      ∀ p q a b, H.Adj p q → H.Adj a b → s(p,q) ≠ s(a,b) →
        ∀ z ∈ segment ℝ p q ∩ segment ℝ a b, (z = p ∨ z = q) ∧ (z = a ∨ z = b) := by
-- BODY
  classical
  obtain ⟨M, endpoints, hits⟩ := SegmentArrangementMarks F
  let side (e : (ℝ × ℝ) × (ℝ × ℝ)) := segment ℝ e.1 e.2
  let clean (p q : ℝ × ℝ) := ∀ z ∈ M, z ∈ segment ℝ p q → z = p ∨ z = q
  let H : SimpleGraph (ℝ × ℝ) := {
    Adj := fun p q => p ≠ q ∧ p ∈ M ∧ q ∈ M ∧ (∃ e ∈ F, segment ℝ p q ⊆ side e) ∧ clean p q
    symm := by
      constructor
      rintro p q ⟨hne, hp, hq, eSub, noMark⟩
      rw [segment_symm ℝ q p]
      refine ⟨hne.symm, hq, hp, eSub, fun z hz h => (noMark z hz ?_).symm⟩
      rwa [segment_symm]
    loopless := ⟨fun p h => h.1 rfl⟩ }
  refine ⟨H, M.finite_toSet.subset (fun p ⟨_, hp⟩ => hp.2.1),
    fun _ _ h => h.2.2.2.1, ?_, ?_⟩
  · intro e he
    let R (p q : ℝ × ℝ) := H.Adj p q ∧ segment ℝ p q ⊆ side e
    let marks (p q : ℝ × ℝ) := M.filter (· ∈ segment ℝ p q)
    have reach (n : ℕ) (p q : ℝ × ℝ) (hp : p ∈ M) (hq : q ∈ M)
        (sub : segment ℝ p q ⊆ side e) (hn : (marks p q).card = n) :
        Relation.ReflTransGen R p q := by
      induction n using Nat.strong_induction_on generalizing p q with
      | h n ih =>
        by_cases same : p = q
        · subst q; exact .refl
        by_cases hclean : clean p q
        · exact .single ⟨⟨same, hp, hq, ⟨e, he, sub⟩, hclean⟩, sub⟩
        change ¬ ∀ z ∈ M, z ∈ segment ℝ p q → z = p ∨ z = q at hclean
        push Not at hclean
        obtain ⟨z, hz, hseg, hzp, hzq⟩ := hclean
        have strict : Sbtw ℝ p z q := ⟨mem_segment_iff_wbtw.mp hseg, hzp, hzq⟩
        have left := (convex_segment p q).segment_subset (left_mem_segment ..) hseg
        have right := (convex_segment p q).segment_subset hseg (right_mem_segment ..)
        have smaller {i j k : ℝ × ℝ} (hsub : segment ℝ i j ⊆ segment ℝ p q)
            (hk : k ∈ M) (hkin : k ∈ segment ℝ p q) (hkout : k ∉ segment ℝ i j) :
            (marks i j).card < n := by
          rw [← hn]
          apply Finset.card_lt_card
          refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.monotone_filter_right _ (fun z _ => @hsub z), ?_⟩
          intro eqm
          have hk' : k ∈ marks i j := eqm ▸ Finset.mem_filter.mpr ⟨hk, hkin⟩
          exact hkout (Finset.mem_filter.mp hk').2
        exact (ih _ (smaller left hq (right_mem_segment ..)
          (fun h => strict.not_swap_right (mem_segment_iff_wbtw.mp h))) p z hp hz
          (left.trans sub) rfl).trans (ih _ (smaller right hp (left_mem_segment ..)
          (fun h => strict.not_swap_left (mem_segment_iff_wbtw.mp h))) z q hz hq (right.trans sub) rfl)
    exact reach _ _ _ (endpoints e he).1 (endpoints e he).2 Subset.rfl rfl
  · intro p q a b hpq hab hne z hmeet
    obtain ⟨_, hp, hq, ⟨e, he, hsub⟩, cl⟩ := hpq
    obtain ⟨hab', ha, hb, ⟨f, hf, hsub'⟩, cl'⟩ := hab
    by_cases hm : z ∈ M
    · exact ⟨cl z hm hmeet.1, cl' z hm hmeet.2⟩
    exfalso
    have memHit : z ∈ side e ∩ side f := ⟨hsub hmeet.1, hsub' hmeet.2⟩
    rcases hits e he f hf with none | ⟨l, hl, r, hr, overlap⟩
    · exact (show z ∈ (∅ : Set (ℝ × ℝ)) from none ▸ memHit)
    have hEnds : segment ℝ l r ⊆ side e ∩ side f := overlap.ge
    have contains := MarkedIntervalCoversPiece (M := ↑M)
      (hsub (left_mem_segment ..)) (hsub (right_mem_segment ..))
      (hEnds (left_mem_segment ..)).1 (hEnds (right_mem_segment ..)).1 hl hr cl
      ⟨hmeet.1, overlap ▸ memHit⟩ hm (fun h => hm (h ▸ hp)) (fun h => hm (h ▸ hq))
    have inF : segment ℝ p q ⊆ side f := fun _ h => (hEnds (contains h)).2
    have inside := MarkedIntervalCoversPiece (M := ↑M)
      (hsub' (left_mem_segment ..)) (hsub' (right_mem_segment ..))
      (inF (left_mem_segment ..)) (inF (right_mem_segment ..)) hp hq cl'
      ⟨hmeet.2, hmeet.1⟩ hm (fun h => hm (h ▸ ha)) (fun h => hm (h ▸ hb))
    rcases cl a ha (inside (left_mem_segment ..)) with rfl | rfl <;>
      rcases cl b hb (inside (right_mem_segment ..)) with rfl | rfl <;>
      simp_all [Sym2.eq_swap]
