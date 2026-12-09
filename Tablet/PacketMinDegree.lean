import Tablet.PacketCritical
import Tablet.PacketTrim

-- [TABLET NODE: PacketMinDegree]
theorem PacketMinDegree {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℚ} (hk : 1 ≤ k) (h : PacketCritical G k) :
    ∀ v, 2 ≤ G.degree v := by
-- BODY
  classical
  intro v
  by_contra hv
  have uniqueNeighbor {u u' : V} (hu : G.Adj v u) (hu' : G.Adj v u') : u = u' := by
    by_contra hne
    apply hv
    exact Finset.one_lt_card.mpr
      ⟨u, (G.mem_neighborFinset v u).mpr hu, u', (G.mem_neighborFinset v u').mpr hu', hne⟩
  obtain ⟨p⟩ := h.2 ({v}ᶜ) (by
    intro he
    have hmem : v ∈ ({v}ᶜ : Set V) := he.symm ▸ Set.mem_univ v
    simp at hmem)
  let B (i : Fin p.n) := insert v (p.active i)
  have hforest (i) : (G.induce (B i)).IsAcyclic := by
    intro x q hq
    -- A cycle through the added vertex would give two distinct neighbors.
    have noAdded (y : B i) (hy : (y : V) = v) (c : (G.induce (B i)).Walk y y)
        (hc : c.IsCycle) : False := by
      have hs : G.Adj (y : V) (c.snd : V) := c.adj_snd hc.not_nil
      have hp : G.Adj (y : V) (c.penultimate : V) := (c.adj_penultimate hc.not_nil).symm
      rw [hy] at hs hp
      exact hc.snd_ne_penultimate (Subtype.ext (uniqueNeighbor hs hp))
    let e := SimpleGraph.Embedding.induce (G := G) (B i)
    let q' := q.map e.toHom
    have hq' : q'.IsCycle := hq.map e.injective
    have hsupport : ∀ y ∈ q'.support, y ∈ p.active i := by
      intro y hy
      rw [SimpleGraph.Walk.support_map] at hy
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hy
      exact (Set.mem_insert_iff.mp u.property).resolve_left
        (fun he => noAdded u he (q.rotate u hu) (hq.rotate hu))
    have hcycle : (q'.induce (p.active i) hsupport).IsCycle := by
      apply SimpleGraph.Walk.IsCycle.of_map (f := (SimpleGraph.Embedding.induce _).toHom)
      simpa using hq'
    exact p.forest i _ hcycle
  have hm (u : V) (_ : u ∈ (Set.univ : Set V)) : 1 ≤ PacketMass p.weight {i | u ∈ B i} := by
    by_cases hEq : u = v
    · subst u
      simpa [PacketMass, B, p.total] using hk
    · have hmasks : {i | u ∈ B i} = {i | u ∈ p.active i} := by
        ext i
        simp [B, hEq]
      rw [hmasks, p.marginal u (by simpa using hEq)]
  obtain ⟨p', _, _, _, _⟩ :=
    PacketTrim p.weight B p.nonneg p.total (fun _ => Set.subset_univ _) hforest hm
  exact h.1 ⟨p'⟩
