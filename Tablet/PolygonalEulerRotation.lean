import Tablet.PolygonalEdgeRouting
import Mathlib.GroupTheory.Perm.Cycle.Factors

-- [TABLET NODE: PolygonalEulerRotation]
theorem PolygonalEulerRotation {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (R : PolygonalEdgeRouting G)
    (hc : G.Connected) (he : Nonempty G.Dart) :
    ∃ ρ σ : Equiv.Perm G.Dart,
      (∀ v, ρ.IsCycleOn {d | d.fst = v}) ∧
      (∀ d, σ d = ρ d.symm) ∧
      Fintype.card V + σ.cycleFactorsFinset.card = G.edgeFinset.card + 2 := by
-- BODY
  sorry
