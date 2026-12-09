import Tablet.Preamble

-- [TABLET NODE: PlaneDrawable]
def PlaneDrawable {V : Type*} (G : SimpleGraph V) : Prop :=
-- BODY
  ∃ (p : V → ℝ × ℝ) (arc : V → V → ℝ → ℝ × ℝ), Function.Injective p ∧
    (∀ u v, G.Adj u v →
      ContinuousOn (arc u v) (Set.Icc 0 1) ∧ Set.InjOn (arc u v) (Set.Icc 0 1) ∧
      arc u v 0 = p u ∧ arc u v 1 = p v ∧
      Disjoint (arc u v '' Set.Ioo 0 1) (Set.range p)) ∧
    (∀ u v x y, G.Adj u v → G.Adj x y →
      ¬ ((u = x ∧ v = y) ∨ (u = y ∧ v = x)) →
      Disjoint (arc u v '' Set.Ioo 0 1) (arc x y '' Set.Ioo 0 1))
