import Tablet.StarConfiguration
import Tablet.OffshootMask

-- [TABLET NODE: StarGluing]
theorem StarGluing {V : Type*} [Finite V] {G : SimpleGraph V}
    {c : V} {D : Set V} {far : V → V}
    (hstar : StarConfiguration G c D far) {W L O A : Set V}
    (hW : W ⊆ (insert c D)ᶜ) (hf : (G.induce W).IsAcyclic)
    (hL : L ⊆ insert c D)
    (hcenter : c ∈ L → (G.induce (insert c W)).IsAcyclic)
    (hmarkc : c ∈ L → (∃ x ∈ W, G.Adj c x) → c ∈ O)
    (hmarkd : ∀ u ∈ D, far u ∈ W → u ∈ O)
    (hA : OffshootMask G L O A) : (G.induce (W ∪ A)).IsAcyclic := by
-- BODY
  classical
  obtain ⟨hAL, _, hsep⟩ := hA
  have hlocal : A ⊆ insert c D := hAL.trans hL
  intro x q hq
  let e := SimpleGraph.Embedding.induce (G := G) (W ∪ A)
  let p := q.map e.toHom
  have hp : p.IsCycle := hq.map e.injective
  have hactive {v : V} (hv : v ∈ p.support) : v ∈ W ∪ A := by
    rw [SimpleGraph.Walk.support_map] at hv
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hv
    exact y.property
  by_cases hnone : ∀ v ∈ p.support, v ∉ D
  · have exclude (T : Set V) (ht : (G.induce T).IsAcyclic)
        (hs : ∀ v ∈ p.support, v ∈ T) : False := by
      apply ht (p.induce T hs)
      apply SimpleGraph.Walk.IsCycle.of_map (f := (SimpleGraph.Embedding.induce _).toHom)
      simpa using hp
    have hchoice {v : V} (hv : v ∈ p.support) (ha : v ∈ A) : v = c :=
      (Set.mem_insert_iff.mp (hlocal ha)).resolve_right (hnone v hv)
    by_cases hc : c ∈ A
    · apply exclude (insert c W) (hcenter (hAL hc))
      intro v hv
      rcases hactive hv with hw | ha
      · exact Set.mem_insert_of_mem _ hw
      · exact Set.mem_insert_iff.mpr (Or.inl (hchoice hv ha))
    · apply exclude W hf
      intro v hv
      exact (hactive hv).resolve_right (fun ha => hc (hchoice hv ha ▸ ha))
  push Not at hnone
  obtain ⟨u, hus, huD⟩ := hnone
  have localOnCycle {v : V} (hv : v ∈ p.support) (hl : v ∈ insert c D) : v ∈ A :=
    (hactive hv).resolve_left (fun hw => hW hw hl)
  -- At every leaf on the cycle both star edges are forced.
  have leafEdges {v : V} (hv : v ∈ p.support) (hd : v ∈ D) :
      p.toSubgraph.Adj v c ∧ v ∈ O := by
    obtain ⟨hout, hn⟩ := hstar.2.2.2.1 v hd
    have hne : c ≠ far v := fun he => hout (he ▸ Set.mem_insert c D)
    have heq : p.toSubgraph.neighborSet v = {c, far v} := by
      refine Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)
      · exact hn ▸ p.toSubgraph.neighborSet_subset v
      · rw [Set.ncard_pair hne, hp.ncard_neighborSet_toSubgraph_eq_two hv]
    have hc : c ∈ p.toSubgraph.neighborSet v := heq ▸ Set.mem_insert _ _
    have hfar : far v ∈ p.toSubgraph.neighborSet v := by rw [heq]; simp
    have hs := p.mem_verts_toSubgraph.mp (p.toSubgraph.neighborSet_subset_verts v hfar)
    exact ⟨hc, hmarkd v hd ((hactive hs).resolve_right (fun ha => hout (hlocal ha)))⟩
  obtain ⟨huc, huO⟩ := leafEdges hus huD
  have hcs := SimpleGraph.Walk.mem_support_of_adj_toSubgraph huc.symm
  have hcA := localOnCycle hcs (Set.mem_insert c D)
  have huA := localOnCycle hus (Set.mem_insert_of_mem c huD)
  have hucA : (G.induce A).Adj ⟨u, huA⟩ ⟨c, hcA⟩ := huc.adj_sub
  obtain ⟨v, hv, hvu⟩ := Set.exists_ne_of_one_lt_ncard
    (by rw [hp.ncard_neighborSet_toSubgraph_eq_two hcs]; decide) u
  have hcv : p.toSubgraph.Adj c v := hv
  by_cases hw : v ∈ W
  · have hcO := hmarkc (hAL hcA) ⟨v, hw, hcv.adj_sub⟩
    exact hsep _ _ huO hcO hucA.ne hucA.reachable
  · have hvs := SimpleGraph.Walk.mem_support_of_adj_toSubgraph hcv.symm
    have hvA := (hactive hvs).resolve_left hw
    have hvD := (Set.mem_insert_iff.mp (hlocal hvA)).resolve_left hcv.ne.symm
    have hvO := (leafEdges hvs hvD).2
    have hcvA : (G.induce A).Adj ⟨c, hcA⟩ ⟨v, hvA⟩ := hcv.adj_sub
    exact hsep _ _ huO hvO (fun he => hvu (congrArg Subtype.val he).symm)
      (hucA.reachable.trans hcvA.reachable)
