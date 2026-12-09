import Tablet.ChargeConservation

open scoped BigOperators

-- [TABLET NODE: Discharging]
theorem Discharging {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h : 3 * (∑ v, G.degree v) < 10 * Fintype.card V) :
    (∃ v, G.degree v ≤ 1) ∨
    (∃ u v, G.Adj u v ∧ G.degree u = 2 ∧ G.degree v = 2) ∨
    (∃ v, 3 ≤ G.degree v ∧ G.degree v ≤ 9 ∧ EffectiveDegree G v ≤ 2) ∨
    (∃ v a b, G.degree v = 3 ∧ G.Adj v a ∧ G.Adj v b ∧ a ≠ b ∧
      LightVertex G a ∧ LightVertex G b) := by
-- BODY
  sorry
