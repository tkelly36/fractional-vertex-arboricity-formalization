import Tablet.Preamble
import Mathlib.Analysis.Convex.Segment

-- [TABLET NODE: PolygonalEdgeRouting]
structure PolygonalEdgeRouting {V : Type*} (G : SimpleGraph V) where
-- BODY
  point : V → ℝ × ℝ
  radius : V → ℝ
  positive : ∀ v, 0 < radius v
  separate : ∀ u v, u ≠ v → radius u + radius v < dist (point u) (point v)
  orient : G.edgeSet → G.Dart
  represents : ∀ e, (orient e).edge = e.val
  corridor : G.edgeSet → Set (ℝ × ℝ)
  isOpen_corridor : ∀ e, IsOpen (corridor e)
  disjoint_corridors : Pairwise fun e e' => Disjoint (corridor e) (corridor e')
  avoids : ∀ e v, v ≠ (orient e).fst → v ≠ (orient e).snd →
    Disjoint (corridor e) (Metric.closedBall (point v) (radius v))
  ports : G.edgeSet → (ℝ × ℝ) × (ℝ × ℝ)
  tail_port : ∀ e, dist (ports e).1 (point (orient e).fst) = radius (orient e).fst
  head_port : ∀ e, dist (ports e).2 (point (orient e).snd) = radius (orient e).snd
  chain : ∀ e, Relation.ReflTransGen (fun x y => segment ℝ x y ⊆ corridor e)
    (ports e).1 (ports e).2
