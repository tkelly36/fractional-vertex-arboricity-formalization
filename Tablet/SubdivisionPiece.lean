import Tablet.PolygonalEdgeRouting

-- [TABLET NODE: SubdivisionPiece]
def SubdivisionPiece {V : Type*} {G : SimpleGraph V} (R : PolygonalEdgeRouting G)
    (n : G.edgeSet → ℕ) (e : G.edgeSet) (s : Bool ⊕ Fin (n e)) :
    (V ⊕ (Σ e, Fin (n e + 1))) × (V ⊕ (Σ e, Fin (n e + 1))) :=
-- BODY
  match s with
  | .inl b => (.inl (bif b then (R.orient e).snd else (R.orient e).fst),
      .inr ⟨e, bif b then Fin.last (n e) else 0⟩)
  | .inr i => (.inr ⟨e, i.castSucc⟩, .inr ⟨e, i.succ⟩)
