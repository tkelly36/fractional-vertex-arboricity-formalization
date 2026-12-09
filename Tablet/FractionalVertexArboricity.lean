import Tablet.FractionalArborization

-- [TABLET NODE: FractionalVertexArboricity]
noncomputable def FractionalVertexArboricity {V : Type*} [Finite V] (G : SimpleGraph V) : ℝ :=
-- BODY
  sInf {k : ℝ | 0 < k ∧ FractionalArborization G k}
