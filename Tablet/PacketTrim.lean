import Tablet.ForestPackets

open scoped BigOperators

-- [TABLET NODE: PacketTrim]
theorem PacketTrim {V : Type*} [Finite V] {G : SimpleGraph V} {k : ℚ}
    {S : Set V} {n : ℕ} (w : Fin n → ℚ) (A : Fin n → Set V)
    (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = k)
    (hS : ∀ i, A i ⊆ S) (hf : ∀ i, (G.induce (A i)).IsAcyclic)
    (hc : ∀ v ∈ S, 1 ≤ PacketMass w {i | v ∈ A i}) :
    Nonempty (ForestPackets G k S) := by
-- BODY
  sorry
