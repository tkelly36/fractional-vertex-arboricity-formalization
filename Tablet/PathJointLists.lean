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
  sorry
