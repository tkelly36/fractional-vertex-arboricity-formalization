import Tablet.PacketMass

open scoped BigOperators

-- [TABLET NODE: ForestPackets]
structure ForestPackets {V : Type*} (G : SimpleGraph V) (k : ℚ) (S : Set V) where
-- BODY
  n : ℕ
  weight : Fin n → ℚ
  active : Fin n → Set V
  nonneg : ∀ i, 0 ≤ weight i
  total : ∑ i, weight i = k
  inside : ∀ i, active i ⊆ S
  forest : ∀ i, (G.induce (active i)).IsAcyclic
  marginal : ∀ v ∈ S, PacketMass weight {i | v ∈ active i} = 1
