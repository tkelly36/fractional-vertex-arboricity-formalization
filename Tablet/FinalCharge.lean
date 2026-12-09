import Tablet.LightVertex

open scoped BigOperators

-- [TABLET NODE: FinalCharge]
noncomputable def FinalCharge {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) : ℤ :=
-- BODY
  open Classical in
  let send := fun u x =>
    (if G.degree x = 2 then 4 else 0) +
      (if ¬ LightVertex G u ∧ G.degree x = 3 then 1 else 0 : ℤ)
  6 * (G.degree v : ℤ) - 20 +
    ∑ u ∈ G.neighborFinset v, (send u v - send v u)
