import Tablet.PathGluing
import Tablet.ForestPackets

-- [TABLET NODE: PathJointLists]
theorem PathJointLists {V : Type*} [Finite V] {G : SimpleGraph V}
    {c a b z : V} {x y far : V → V} {arms : V → Set V}
    (hpath : LightPathConfiguration G c a b z x y far arms)
    {ε : ℚ} (he : 0 ≤ ε) (p : ForestPackets G (2 - ε) ({c} : Set V)ᶜ)
    (hn : ∀ u ∈ arms a ∪ arms b,
      PacketMass p.weight {i | u ∈ p.active i ∧ far u ∈ p.active i} = ε) :
    ∃ L O : Fin p.n → Set V,
      (∀ i, c ∈ L i ∧ L i ⊆ ({c, a, b} : Set V) ∧ O i ⊆ L i) ∧
      PacketMass p.weight {i | c ∈ O i} = 1 ∧
      (∀ e ∈ ({a, b} : Set V), let β := PacketMass p.weight {i | e ∉ L i}
        β ≤ 1 - ε ∧ PacketMass p.weight {i | e ∈ O i} ≤ 2 + 6 * ε - 2 * β) ∧
      ∀ i A, OffshootMask G (L i) (O i) A →
        (G.induce ((p.active i \ ({a, b} : Set V)) ∪ A)).IsAcyclic := by
-- BODY
  classical
  let E : Set V := {a, b}
  let W (i : Fin p.n) := p.active i \ E
  have hcE : c ∉ E := hpath.2.1
  have hW (i) : W i ⊆ (insert c E)ᶜ := by
    intro v hv h
    rcases Set.mem_insert_iff.mp h with rfl | hvE
    · exact p.inside i hv.1 rfl
    · exact hv.2 hvE
  -- Enlarge the old endpoints jointly, keeping the exterior fixed.
  have chooseEnds (i) : ∃ R : Set V, R ⊆ E ∧ p.active i ∩ E ⊆ R ∧
      (G.induce (W i ∪ R)).IsAcyclic ∧
      ∀ e ∈ E, e ∉ R → ¬ (G.induce (insert e (W i ∪ R))).IsAcyclic := by
    let F : Set (Set V) := {S | S ⊆ E ∧ p.active i ∩ E ⊆ S ∧
      (G.induce (W i ∪ S)).IsAcyclic}
    have hold : W i ∪ (p.active i ∩ E) = p.active i :=
      Set.sdiff_union_inter _ _
    have hF : p.active i ∩ E ∈ F :=
      ⟨Set.inter_subset_right, Set.Subset.rfl, hold.symm ▸ p.forest i⟩
    obtain ⟨R, hR, hmax⟩ := F.toFinite.exists_maximal ⟨_, hF⟩
    refine ⟨R, hR.1, hR.2.1, hR.2.2, ?_⟩
    intro e he hn hf
    have hins : insert e R ∈ F :=
      ⟨Set.insert_subset he hR.1, hR.2.1.trans (Set.subset_insert _ _),
        by rwa [Set.union_insert]⟩
    exact hn (hmax hins (Set.subset_insert e R) (Set.mem_insert e R))
  choose R hRE hOld hForest hReject using chooseEnds
  let T (e : V) (i : Fin p.n) := ∃ u ∈ arms e, u ∈ W i ∧ far u ∈ W i
  let L (i : Fin p.n) := insert c (R i)
  let O (i : Fin p.n) : Set V := {v | (v = c ∧ z ∈ W i) ∨
    (v ∈ R i ∧ (x v ∈ W i ∨ y v ∈ W i ∨ T v i))}
  have hOL (i) : O i ⊆ L i := fun _ hv =>
    hv.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  have extMem {v : V} (hv : v ∉ insert c E) (i) :
      v ∈ W i ↔ v ∈ p.active i :=
    ⟨And.left, fun h => ⟨h, fun hE => hv (Set.mem_insert_of_mem c hE)⟩⟩
  have extMass {v : V} (hv : v ∉ insert c E) :
      PacketMass p.weight {i | v ∈ W i} = 1 := by
    simpa only [extMem hv] using
      p.marginal v (fun h => hv (Or.inl h))
  refine ⟨L, O, fun i => ⟨Set.mem_insert _ _, Set.insert_subset_insert (hRE i), hOL i⟩,
    ?_, ?_, ?_⟩
  · have h (i) : c ∈ O i ↔ z ∈ W i := by
      have hc : c ∉ R i := fun h => hcE (hRE i h)
      simp [O, hc]
    simpa only [h] using extMass hpath.2.2.1
  · intro e heE
    dsimp only
    have hec : e ≠ c := fun h => hcE (h ▸ heE)
    have hLe (i) : e ∈ L i ↔ e ∈ R i := by simp [L, hec]
    have hOe (i) : e ∈ O i ↔ e ∈ R i ∧ (x e ∈ W i ∨ y e ∈ W i ∨ T e i) := by
      simp [O, hec]
    obtain ⟨_, hxout, hyout, _, _, hcard, hNe, harm⟩ := hpath.2.2.2.2 e heE
    constructor
    · have hsum : PacketMass p.weight {i | e ∉ L i} +
          PacketMass p.weight {i | e ∈ p.active i} ≤ ∑ i, p.weight i := by
        unfold PacketMass
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_le_sum
        intro i _
        by_cases ho : e ∈ p.active i
        · have hr := hOld i (show e ∈ p.active i ∩ E from ⟨ho, heE⟩)
          simp [hLe, hr, ho]
        · by_cases hr : e ∈ R i <;> simp [hLe, hr, ho, p.nonneg]
      rw [p.marginal e hec, p.total] at hsum
      linarith
    · -- Away from arm overlaps, a rejection cycle uses both ordinary neighbors.
      have blocked (i) (hr : e ∉ R i) (ht : ¬ T e i) : x e ∈ W i ∧ y e ∈ W i := by
        have hcy := hReject i e heE hr
        unfold SimpleGraph.IsAcyclic at hcy
        push Not at hcy
        obtain ⟨s, q, hq⟩ := hcy
        let emb := SimpleGraph.Embedding.induce (G := G) (insert e (W i ∪ R i))
        let r := q.map emb.toHom
        have hcycle : r.IsCycle := hq.map emb.injective
        have hs {v} (hv : v ∈ r.support) : v ∈ insert e (W i ∪ R i) := by
          rw [SimpleGraph.Walk.support_map] at hv
          obtain ⟨t, _, rfl⟩ := List.mem_map.mp hv
          exact t.property
        have hes : e ∈ r.support := by
          by_contra hn
          have hsub (v) (hv : v ∈ r.support) : v ∈ W i ∪ R i :=
            (Set.mem_insert_iff.mp (hs hv)).resolve_left (fun h => hn (h ▸ hv))
          apply hForest i (r.induce _ hsub)
          apply SimpleGraph.Walk.IsCycle.of_map (f := (SimpleGraph.Embedding.induce _).toHom)
          simpa using hcycle
        have ext {v} (hv : v ∈ r.support) (hout : v ∉ E) : v ∈ W i :=
          ((Set.mem_insert_iff.mp (hs hv)).resolve_left (fun h => hout (h ▸ heE))).resolve_right
            (fun h => hout (hRE i h))
        have other {v} (hv : v ∈ r.support) (t : V) :
            ∃ u, r.toSubgraph.Adj v u ∧ u ≠ t :=
          Set.exists_ne_of_one_lt_ncard (s := r.toSubgraph.neighborSet v)
            (by rw [hcycle.ncard_neighborSet_toSubgraph_eq_two hv]; decide) t
        have ordinary {u} (hu : r.toSubgraph.Adj e u) : u = x e ∨ u = y e := by
          have hus := SimpleGraph.Walk.mem_support_of_adj_toSubgraph hu.symm
          have huc : u ≠ c := by
            intro h
            exact hW i (ext (h ▸ hus) hcE) (Set.mem_insert c E)
          have hN : u ∈ G.neighborSet e := hu.adj_sub
          rw [hNe] at hN
          rcases (Set.mem_insert_iff.mp hN).resolve_left huc with hx | h
          · exact Or.inl hx
          rcases Set.mem_insert_iff.mp h with hy | ha
          · exact Or.inr hy
          obtain ⟨huout, hfout, _, hNu⟩ := harm u ha
          obtain ⟨w, huw, hwe⟩ := other hus e
          have hw : w ∈ G.neighborSet u := huw.adj_sub
          rw [hNu] at hw
          have hwfar : w = far u := (Set.mem_insert_iff.mp hw).resolve_left hwe
          have hfs : far u ∈ r.support :=
            hwfar ▸ SimpleGraph.Walk.mem_support_of_adj_toSubgraph huw.symm
          exact (ht ⟨u, ha, ext hus (fun h => huout (Or.inr h)),
            ext hfs (fun h => hfout (Or.inr h))⟩).elim
        obtain ⟨u, hu, huy⟩ := other hes (y e)
        obtain ⟨v, hv, hvx⟩ := other hes (x e)
        have hux := (ordinary hu).resolve_right huy
        have hvy := (ordinary hv).resolve_left hvx
        exact ⟨ext (hux ▸ SimpleGraph.Walk.mem_support_of_adj_toSubgraph hu.symm)
          (fun h => hxout (Or.inr h)),
          ext (hvy ▸ SimpleGraph.Walk.mem_support_of_adj_toSubgraph hv.symm)
          (fun h => hyout (Or.inr h))⟩
      -- Charge the union of arm overlaps to the sum of their normalized masses.
      let D := (arms e).toFinite.toFinset
      let incident (u : V) (i : Fin p.n) : ℚ :=
        if u ∈ p.active i ∧ far u ∈ p.active i then p.weight i else 0
      have hD {u} : u ∈ D ↔ u ∈ arms e := Set.Finite.mem_toFinset _
      have hinc (u i) : 0 ≤ incident u i := by
        dsimp [incident]
        split <;> simp [p.nonneg]
      have hTmass : PacketMass p.weight {i | T e i} ≤ 2 * ε := calc
        _ ≤ ∑ i, ∑ u ∈ D, incident u i := by
          unfold PacketMass
          apply Finset.sum_le_sum
          intro i _
          by_cases ht : T e i
          · simp only [Set.mem_ofPred_eq, ht, if_true]
            obtain ⟨u, ha, hu, hf⟩ := ht
            have h := Finset.single_le_sum (fun v (_ : v ∈ D) => hinc v i) (hD.mpr ha)
            simpa only [incident, if_pos (And.intro hu.1 hf.1)] using h
          · simp only [Set.mem_ofPred_eq, ht, if_false]
            exact Finset.sum_nonneg fun u _ => hinc u i
        _ = ∑ u ∈ D, ∑ i, incident u i := Finset.sum_comm
        _ = ∑ _u ∈ D, ε := by
          apply Finset.sum_congr rfl
          intro u hu
          have ha := hD.mp hu
          have hab : u ∈ arms a ∪ arms b := by
            rcases Set.mem_insert_iff.mp heE with ha' | hb'
            · exact Or.inl (ha' ▸ ha)
            · exact Or.inr ((Set.mem_singleton_iff.mp hb') ▸ ha)
          refine Eq.trans ?_ (hn u hab)
          unfold PacketMass
          apply Finset.sum_congr rfl
          intro i _
          by_cases h : u ∈ p.active i ∧ far u ∈ p.active i <;> simp [incident, h]
        _ = (D.card : ℚ) * ε := by simp [nsmul_eq_mul]
        _ ≤ 2 * ε := by
          have hd : D.card ≤ 2 := by simpa only [D, ← Set.ncard_eq_toFinset_card] using hcard
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd) he
      -- Pointwise: rejection charges two, marking charges one, and they are disjoint.
      have hcount : 2 * PacketMass p.weight {i | e ∉ L i} +
          PacketMass p.weight {i | e ∈ O i} ≤ PacketMass p.weight {i | x e ∈ W i} +
          PacketMass p.weight {i | y e ∈ W i} + 3 * PacketMass p.weight {i | T e i} := by
        unfold PacketMass
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_le_sum
        intro i _
        simp only [Set.mem_ofPred_eq, hLe, hOe]
        have hw := p.nonneg i
        by_cases ht : T e i
        · by_cases hr : e ∈ R i <;> by_cases hx : x e ∈ W i <;> by_cases hy : y e ∈ W i <;>
            simp [hr, ht, hx, hy] <;> linarith only [hw]
        · by_cases hr : e ∈ R i
          · by_cases hx : x e ∈ W i <;> by_cases hy : y e ∈ W i <;> simp [hr, hx, hy, ht, hw]
          · obtain ⟨hx, hy⟩ := blocked i hr ht
            simp [hr, hx, hy, ht, two_mul]
      rw [extMass hxout, extMass hyout] at hcount
      linarith only [hcount, hTmass]
  · intro i A hA
    exact PathGluing hpath (hW i) (hRE i) (hForest i) Set.Subset.rfl
      (fun _ hz => Or.inl ⟨rfl, hz⟩) (fun _ hr hm => Or.inr ⟨hr, hm⟩) hA
