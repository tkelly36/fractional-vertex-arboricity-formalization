import Tablet.ForestPackets

-- [TABLET NODE: PacketCritical]
def PacketCritical {V : Type*} (G : SimpleGraph V) (k : ℚ) : Prop :=
-- BODY
  ¬ Nonempty (ForestPackets G k Set.univ) ∧
    ∀ S : Set V, S ≠ Set.univ → Nonempty (ForestPackets G k S)
