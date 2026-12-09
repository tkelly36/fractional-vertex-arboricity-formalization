import Tablet.PlaneDrawable

-- [TABLET NODE: PlanarFaceBound]
theorem PlanarFaceBound {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hp : PlaneDrawable G) (hg : 5 ≤ G.egirth)
    (hc : G.Connected) (hd : ∀ v, 2 ≤ G.degree v) :
    ∃ f : ℕ, Fintype.card V + f = G.edgeFinset.card + 2 ∧
      5 * f ≤ 2 * G.edgeFinset.card := by
-- BODY
  sorry
