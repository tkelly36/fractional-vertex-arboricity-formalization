import Tablet.LightPathConfiguration
import Tablet.OffshootMask

-- [TABLET NODE: PathGluing]
theorem PathGluing {V : Type*} [Finite V] {G : SimpleGraph V}
    {c a b z : V} {x y far : V → V} {arms : V → Set V}
    (hpath : LightPathConfiguration G c a b z x y far arms)
    {W R L O A : Set V}
    (hW : W ⊆ ({c, a, b} : Set V)ᶜ) (hR : R ⊆ ({a, b} : Set V))
    (hf : (G.induce (W ∪ R)).IsAcyclic) (hL : L ⊆ insert c R)
    (hmc : c ∈ L → z ∈ W → c ∈ O)
    (hme : ∀ e ∈ R, (x e ∈ W ∨ y e ∈ W ∨
      ∃ u ∈ arms e, u ∈ W ∧ far u ∈ W) → e ∈ O)
    (hA : OffshootMask G L O A) :
    (G.induce (W ∪ A)).IsAcyclic := by
-- BODY
  classical
  obtain ⟨hAL, _, hsep⟩ := hA
  have hlocal : A ⊆ insert c R := hAL.trans hL
  have htriple : A ⊆ ({c, a, b} : Set V) := hlocal.trans (Set.insert_subset_insert hR)
  obtain ⟨_, _, hzout, hNc, hends⟩ := hpath
  intro s q hq
  let i := SimpleGraph.Embedding.induce (G := G) (W ∪ A)
  let p := q.map i.toHom
  have hp : p.IsCycle := hq.map i.injective
  have hactive {v : V} (hv : v ∈ p.support) : v ∈ W ∪ A := by
    rw [SimpleGraph.Walk.support_map] at hv
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hv
    exact w.property
  by_cases hc : c ∈ p.support
  swap
  · have hs : ∀ v ∈ p.support, v ∈ W ∪ R := by
      intro v hv
      rcases hactive hv with hw | ha
      · exact Or.inl hw
      · exact Or.inr ((Set.mem_insert_iff.mp (hlocal ha)).resolve_left (fun h => hc (h ▸ hv)))
    apply hf (p.induce (W ∪ R) hs)
    apply SimpleGraph.Walk.IsCycle.of_map (f := (SimpleGraph.Embedding.induce _).toHom)
    simpa using hp
  have inside {v : V} (hv : v ∈ p.support) (ht : v ∈ ({c, a, b} : Set V)) : v ∈ A :=
    (hactive hv).resolve_left (fun hw => hW hw ht)
  have outside {v : V} (hv : v ∈ p.support) (ht : v ∉ ({c, a, b} : Set V)) : v ∈ W :=
    (hactive hv).resolve_right (fun ha => ht (htriple ha))
  have other {v : V} (hv : v ∈ p.support) (t : V) :
      ∃ u, p.toSubgraph.Adj v u ∧ u ≠ t :=
    Set.exists_ne_of_one_lt_ncard (s := p.toSubgraph.neighborSet v)
      (by rw [hp.ncard_neighborSet_toSubgraph_eq_two hv]; decide) t
  have hcA := inside hc (Set.mem_insert c _)
  -- A cycle edge from the center to an end forces a mark at that end.
  have markedEnd {e : V} (hce : p.toSubgraph.Adj c e) (he : e ∈ ({a, b} : Set V)) :
      e ∈ A ∧ e ∈ O := by
    have hes := SimpleGraph.Walk.mem_support_of_adj_toSubgraph hce.symm
    have heA := inside hes (Set.mem_insert_of_mem c he)
    refine ⟨heA, hme e ((Set.mem_insert_iff.mp (hlocal heA)).resolve_left hce.ne.symm) ?_⟩
    obtain ⟨_, hxout, hyout, _, _, _, hNe, harm⟩ := hends e he
    obtain ⟨u, heu, huc⟩ := other hes c
    have hus := SimpleGraph.Walk.mem_support_of_adj_toSubgraph heu.symm
    have hu : u ∈ G.neighborSet e := heu.adj_sub
    rw [hNe] at hu
    rcases (Set.mem_insert_iff.mp hu).resolve_left huc with rfl | hrest
    · exact Or.inl (outside hus hxout)
    · rcases Set.mem_insert_iff.mp hrest with rfl | hua
      · exact Or.inr (Or.inl (outside hus hyout))
      · obtain ⟨huout, hfout, _, hNu⟩ := harm u hua
        obtain ⟨w, huw, hwe⟩ := other hus e
        have hw : w ∈ G.neighborSet u := huw.adj_sub
        rw [hNu] at hw
        have hwfar : w = far u := (Set.mem_insert_iff.mp hw).resolve_left hwe
        have hfs : far u ∈ p.support :=
          hwfar ▸ SimpleGraph.Walk.mem_support_of_adj_toSubgraph huw.symm
        exact Or.inr (Or.inr ⟨u, hua, outside hus huout, outside hfs hfout⟩)
  have isEnd {v : V} (hcv : p.toSubgraph.Adj c v) (hvz : v ≠ z) :
      v ∈ ({a, b} : Set V) := by
    have hv : v ∈ G.neighborSet c := hcv.adj_sub
    rw [hNc] at hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv ⊢
    exact hv.elim Or.inl (fun h => Or.inr (h.resolve_right hvz))
  obtain ⟨e, hce, hez⟩ := other hc z
  obtain ⟨heA, heO⟩ := markedEnd hce (isEnd hce hez)
  have hecA : (G.induce A).Adj ⟨e, heA⟩ ⟨c, hcA⟩ := hce.symm.adj_sub
  obtain ⟨v, hcv, hve⟩ := other hc e
  by_cases hvz : v = z
  · subst v
    have hzW := outside (SimpleGraph.Walk.mem_support_of_adj_toSubgraph hcv.symm) hzout
    exact hsep _ _ heO (hmc (hAL hcA) hzW) hecA.ne hecA.reachable
  · obtain ⟨hvA, hvO⟩ := markedEnd hcv (isEnd hcv hvz)
    have hcvA : (G.induce A).Adj ⟨c, hcA⟩ ⟨v, hvA⟩ := hcv.adj_sub
    exact hsep _ _ heO hvO (fun heq => hve (congrArg Subtype.val heq).symm)
      (hecA.reachable.trans hcvA.reachable)
