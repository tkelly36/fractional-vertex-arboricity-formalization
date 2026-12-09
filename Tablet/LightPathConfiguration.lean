import Tablet.Preamble

-- [TABLET NODE: LightPathConfiguration]
def LightPathConfiguration {V : Type*} [Finite V] (G : SimpleGraph V) (c a b z : V)
    (x y far : V → V) (arms : V → Set V) : Prop :=
-- BODY
  a ≠ b ∧ c ∉ ({a, b} : Set V) ∧ z ∉ ({c, a, b} : Set V) ∧
    G.neighborSet c = {a, b, z} ∧
    ∀ e ∈ ({a, b} : Set V),
      x e ≠ y e ∧ x e ∉ ({c, a, b} : Set V) ∧ y e ∉ ({c, a, b} : Set V) ∧
      x e ∉ arms a ∪ arms b ∧ y e ∉ arms a ∪ arms b ∧
      (arms e).ncard ≤ 2 ∧
      G.neighborSet e = insert c (insert (x e) (insert (y e) (arms e))) ∧
      ∀ u ∈ arms e, u ∉ ({c, a, b} : Set V) ∧
        far u ∉ ({c, a, b} : Set V) ∧ far u ∉ arms a ∪ arms b ∧
        G.neighborSet u = {e, far u}
