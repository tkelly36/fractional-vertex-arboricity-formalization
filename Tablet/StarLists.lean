import Tablet.StarGluing
import Tablet.ForestPackets

-- [TABLET NODE: StarLists]
theorem StarLists {V : Type*} [Finite V] {G : SimpleGraph V}
    {c : V} {D : Set V} {far : V → V} (hstar : StarConfiguration G c D far)
    {ε : ℚ} (p : ForestPackets G (2 - ε) Dᶜ) :
    ∃ L O : Fin p.n → Set V,
      (∀ i, L i ⊆ insert c D ∧ O i ⊆ L i ∧ D ⊆ L i) ∧
      (∀ u ∈ D, PacketMass p.weight {i | u ∈ O i} = 1) ∧
      (let β := PacketMass p.weight {i | c ∉ L i}
       β ≤ 1 - ε ∧ PacketMass p.weight {i | c ∈ O i} ≤ 2 - 2 * β) ∧
      ∀ i A, OffshootMask G (L i) (O i) A →
        (G.induce ((p.active i \ {c}) ∪ A)).IsAcyclic := by
-- BODY
  sorry
