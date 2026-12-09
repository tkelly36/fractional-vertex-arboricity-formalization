import Tablet.PolygonalEdgeRouting
import Tablet.SegmentChainFirstContact

open Set Metric

-- [TABLET NODE: RoutedChainClipping]
theorem RoutedChainClipping {V : Type*} {G : SimpleGraph V}
    (R : PolygonalEdgeRouting G) (e : G.edgeSet) :
    let u := (R.orient e).fst
    let v := (R.orient e).snd
    ∃ a b : ℝ × ℝ, a ∈ sphere (R.point u) (R.radius u) ∧
      b ∈ sphere (R.point v) (R.radius v) ∧
      Relation.ReflTransGen (fun p q => segment ℝ p q ⊆ R.corridor e ∩
        {z | (z ∈ closedBall (R.point u) (R.radius u) → z = a) ∧
             (z ∈ closedBall (R.point v) (R.radius v) → z = b)}) a b := by
-- BODY
  let u := (R.orient e).fst
  let v := (R.orient e).snd
  let A := closedBall (R.point u) (R.radius u)
  let B := closedBall (R.point v) (R.radius v)
  have dis : Disjoint A B :=
    closedBall_disjoint_closedBall (R.separate u v (R.orient e).adj.ne)
  have hx : (R.ports e).1 ∈ A := (R.tail_port e).le
  have hy : (R.ports e).2 ∈ B := (R.head_port e).le
  have rev {S : Set (ℝ × ℝ)} {p q : ℝ × ℝ}
      (h : Relation.ReflTransGen (fun i j => segment ℝ i j ⊆ S) p q) :
      Relation.ReflTransGen (fun i j => segment ℝ i j ⊆ S) q p := by
    induction h with
    | refl => exact .refl
    | tail _ hij ih =>
      apply ih.head
      rw [segment_symm]
      exact hij
  obtain ⟨b, hb, toB⟩ := SegmentChainFirstContact (D := B) isClosed_closedBall
    (Set.disjoint_left.mp dis hx) hy (R.chain e)
  have hb' : b ∈ sphere (R.point v) (R.radius v) := frontier_closedBall_subset_sphere hb.2
  obtain ⟨a, ha, toA⟩ := SegmentChainFirstContact (D := A) isClosed_closedBall
    (Set.disjoint_right.mp dis (sphere_subset_closedBall hb')) hx (rev toB)
  refine ⟨a, b, frontier_closedBall_subset_sphere ha.2, hb', ?_⟩
  refine Relation.ReflTransGen.mono ?_ _ _ (rev toA)
  intro i j hij z hz
  obtain ⟨⟨hU, hB⟩, hA⟩ := hij hz
  exact ⟨hU, hA, hB⟩
