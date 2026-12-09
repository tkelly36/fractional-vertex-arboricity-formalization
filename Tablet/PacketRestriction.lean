import Tablet.ForestPackets

-- [TABLET NODE: PacketRestriction]
theorem PacketRestriction {V : Type*} {G : SimpleGraph V} {k : ℚ}
    {S T : Set V} (p : ForestPackets G k S) (h : T ⊆ S) :
    (∀ i, (G.induce (p.active i ∩ T)).IsAcyclic) ∧
    (∀ v ∈ T, PacketMass p.weight {i | v ∈ p.active i ∩ T} = 1) := by
-- BODY
  constructor
  · intro i
    exact (p.forest i).embedding (G.induceHomOfLE Set.inter_subset_left)
  · intro v hv
    have heq : {i | v ∈ p.active i ∩ T} = {i | v ∈ p.active i} := by
      ext i
      change (v ∈ p.active i ∧ v ∈ T) ↔ v ∈ p.active i
      exact ⟨And.left, fun hi => ⟨hi, hv⟩⟩
    rw [heq, p.marginal v (h hv)]
