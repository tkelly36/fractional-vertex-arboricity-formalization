import Tablet.SegmentArrangementSubdivision

open Set

-- [TABLET NODE: SimplePolygonalChainExtraction]
theorem SimplePolygonalChainExtraction {U : Set (ℝ × ℝ)} {x y : ℝ × ℝ} (hne : x ≠ y)
    (chain : Relation.ReflTransGen (fun p q => segment ℝ p q ⊆ U) x y) :
    ∃ n : ℕ, 0 < n ∧ ∃ f : Fin (n+1) ↪ ℝ × ℝ, f 0 = x ∧ f (Fin.last n) = y ∧
      (∀ i : Fin n, segment ℝ (f i.castSucc) (f i.succ) ⊆ U) ∧
      ∀ i j : Fin n, i ≠ j →
        ∀ z ∈ segment ℝ (f i.castSucc) (f i.succ) ∩ segment ℝ (f j.castSucc) (f j.succ),
          (z = f i.castSucc ∨ z = f i.succ) ∧ (z = f j.castSucc ∨ z = f j.succ) := by
-- BODY
  classical
  have family : ∃ F : Finset ((ℝ × ℝ) × (ℝ × ℝ)),
      (∀ e ∈ F, segment ℝ e.1 e.2 ⊆ U) ∧
      Relation.ReflTransGen (fun p q => (p,q) ∈ F) x y := by
    clear hne
    induction chain with
    | refl => exact ⟨∅, by simp, .refl⟩
    | @tail p q _ hseg ih =>
      obtain ⟨F, hF, hw⟩ := ih
      refine ⟨insert (p,q) F, ?_, (Relation.ReflTransGen.mono
        (p := fun i j => (i,j) ∈ insert (p,q) F)
        (fun i j h => Finset.mem_insert_of_mem h) _ _ hw).tail (Finset.mem_insert_self ..)⟩
      intro e he
      rcases Finset.mem_insert.mp he with rfl | h
      · exact hseg
      · exact hF e h
  obtain ⟨F, hF, hw⟩ := family
  obtain ⟨H, _, contained, trace, cross⟩ := SegmentArrangementSubdivision F
  have reach : H.Reachable x y := by
    rw [SimpleGraph.reachable_iff_reflTransGen]
    refine Relation.reflTransGen_closed ?_ _ _ hw
    intro p q h
    exact Relation.ReflTransGen.mono (p := H.Adj) (fun _ _ h => h.1) _ _ (trace (p,q) h)
  obtain ⟨w, path⟩ := reach.exists_isPath
  let f : Fin (w.length+1) ↪ ℝ × ℝ := ⟨fun i => w.getVert i, by
    intro i j hij
    exact Fin.ext (path.getVert_injOn (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt) hij)⟩
  have adj (i : Fin w.length) : H.Adj (f i.castSucc) (f i.succ) :=
    w.adj_getVert_succ i.isLt
  refine ⟨w.length, Nat.pos_of_ne_zero (fun h => hne (by
    simpa [h] using w.getVert_length)), f, w.getVert_zero, w.getVert_length, ?_, ?_⟩
  · intro i
    obtain ⟨e, he, hs⟩ := contained _ _ (adj i)
    exact hs.trans (hF e he)
  · intro i j hdiff
    apply cross _ _ _ _ (adj i) (adj j)
    intro heq
    rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, h'⟩
    · exact hdiff (Fin.ext (congrArg (fun t : Fin (w.length+1) => t.val) (f.injective h)))
    · have h₁ : i.val = j.val+1 := congrArg Fin.val (f.injective h)
      have h₂ : i.val+1 = j.val := congrArg Fin.val (f.injective h')
      omega
