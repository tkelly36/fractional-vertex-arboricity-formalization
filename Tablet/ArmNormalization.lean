import Tablet.ForestPackets

-- [TABLET NODE: ArmNormalization]
theorem ArmNormalization {V : Type*} [Finite V] {G : SimpleGraph V}
    {S U : Set V} {ε : ℚ} (he : 0 ≤ ε) (hU : U ⊆ S) (far : V → V)
    (hfar : ∀ u ∈ U, far u ∈ S \ U ∧ ∃ e : V, e ≠ far u ∧
      G.neighborSet u = {e, far u})
    (p : ForestPackets G (2 - ε) S) :
    ∃ q : ForestPackets G (2 - ε) S, ∀ u ∈ U,
      PacketMass q.weight {i | u ∈ q.active i ∧ far u ∈ q.active i} = ε := by
-- BODY
  sorry
