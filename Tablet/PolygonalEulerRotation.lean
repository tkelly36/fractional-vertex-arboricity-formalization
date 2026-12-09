import Tablet.PolygonalEdgeRouting
import Tablet.RoutedChainClipping
import Tablet.SimplePolygonalChainExtraction
import Tablet.PolygonalRayCrossingParity
import Tablet.OrientedBoundarySplice
import Tablet.OrientedContourDartCycles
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
  have cores (e : G.edgeSet) :
      let u := (R.orient e).fst
      let v := (R.orient e).snd
      ∃ n : ℕ, 0 < n ∧ ∃ f : Fin (n+1) ↪ ℝ × ℝ,
        f 0 ∈ Metric.sphere (R.point u) (R.radius u) ∧
        f (Fin.last n) ∈ Metric.sphere (R.point v) (R.radius v) ∧
        (∀ i : Fin n, segment ℝ (f i.castSucc) (f i.succ) ⊆ R.corridor e ∩
          {z | (z ∈ Metric.closedBall (R.point u) (R.radius u) → z = f 0) ∧
               (z ∈ Metric.closedBall (R.point v) (R.radius v) → z = f (Fin.last n))}) ∧
        ∀ i j : Fin n, i ≠ j →
          ∀ z ∈ segment ℝ (f i.castSucc) (f i.succ) ∩ segment ℝ (f j.castSucc) (f j.succ),
            (z = f i.castSucc ∨ z = f i.succ) ∧ (z = f j.castSucc ∨ z = f j.succ) := by
    obtain ⟨a, b, ha, hb, chain⟩ := RoutedChainClipping R e
    have dis := Metric.closedBall_disjoint_closedBall
      (R.separate _ _ (R.orient e).adj.ne)
    have ne : a ≠ b := fun h => Set.disjoint_left.mp dis
      (Metric.sphere_subset_closedBall ha) (h ▸ Metric.sphere_subset_closedBall hb)
    obtain ⟨n, hn, f, rfl, rfl, hs, hi⟩ := SimplePolygonalChainExtraction ne chain
    exact ⟨n, hn, f, ha, hb, hs, hi⟩
  suffices contours : ∃ (ρ : Equiv.Perm G.Dart) (m : ℕ) (l : Fin m → ℕ)
      (trace : (Σ c, Fin (l c + 1)) ≃ G.Dart),
      (∀ v, ρ.IsCycleOn {d | d.fst = v}) ∧
      (∀ c i, trace ⟨c, i+1⟩ = ρ (trace ⟨c,i⟩).symm) ∧
      Fintype.card V + m = G.edgeFinset.card + 2 by
    obtain ⟨ρ, m, l, trace, localOrder, step, count⟩ := contours
    obtain ⟨σ, hσ, card⟩ := OrientedContourDartCycles ρ
      (fun d => (localOrder d.fst).1.mapsTo (show d.fst = d.fst from rfl)) l trace step
    exact ⟨ρ, σ, localOrder, hσ, card ▸ count⟩
  sorry
