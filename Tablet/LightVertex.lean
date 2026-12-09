import Tablet.EffectiveDegree

-- [TABLET NODE: LightVertex]
def LightVertex {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) : Prop :=
-- BODY
  EffectiveDegree G v ≤ 3 ∧ G.degree v ≤ 5
