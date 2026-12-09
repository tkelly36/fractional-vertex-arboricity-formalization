import Tablet.Preamble

-- [TABLET NODE: EffectiveDegree]
def EffectiveDegree {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) : ℕ :=
-- BODY
  (G.neighborFinset v |>.filter fun u => 3 ≤ G.degree u).card
