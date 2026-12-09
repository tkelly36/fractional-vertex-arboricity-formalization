import Tablet.Preamble

-- [TABLET NODE: StarConfiguration]
def StarConfiguration {V : Type*} [Finite V] (G : SimpleGraph V) (c : V)
    (D : Set V) (far : V → V) : Prop :=
-- BODY
  c ∉ D ∧ 1 ≤ D.ncard ∧ D.ncard ≤ 7 ∧
    (∀ u ∈ D, far u ∉ insert c D ∧ G.neighborSet u = {c, far u}) ∧
    (G.neighborSet c \ D).ncard ≤ 2
