import Tablet.PlaneDrawable
import Tablet.PlaneDrawingRouting
import Tablet.PolygonalEulerRotation
import Tablet.FaceOrbitGirth
import Mathlib.GroupTheory.Perm.Cycle.Type

-- [TABLET NODE: PlanarFaceBound]
theorem PlanarFaceBound {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hp : PlaneDrawable G) (hg : 5 ≤ G.egirth)
    (hc : G.Connected) (hd : ∀ v, 2 ≤ G.degree v) :
    ∃ f : ℕ, Fintype.card V + f = G.edgeFinset.card + 2 ∧
      5 * f ≤ 2 * G.edgeFinset.card := by
-- BODY
  classical
  obtain ⟨R⟩ := PlaneDrawingRouting hp
  obtain ⟨v⟩ := hc.nonempty
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (show 0 < (G.neighborFinset v).card by
    rw [SimpleGraph.card_neighborFinset_eq_degree]; exact lt_of_lt_of_le (by decide) (hd v))
  obtain ⟨ρ, σ, hr, hs, heuler⟩ := PolygonalEulerRotation R hc
    ⟨⟨(v,u), (G.mem_neighborFinset v u).mp hu⟩⟩
  refine ⟨σ.cycleFactorsFinset.card, heuler, ?_⟩
  have hfull : σ.support = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro d
    apply Equiv.Perm.mem_support.mpr
    intro h
    have hj : (σ d).fst = d.snd := by
      rw [hs]
      exact (hr d.snd).1.mapsTo (x := d.symm) rfl
    rw [h] at hj
    exact d.fst_ne_snd hj
  calc
    5 * σ.cycleFactorsFinset.card = ∑ _c ∈ σ.cycleFactorsFinset, 5 := by simp [Nat.mul_comm]
    _ ≤ ∑ c ∈ σ.cycleFactorsFinset, c.support.card := by
      apply Finset.sum_le_sum
      intro c hc
      exact ENat.natCast_le_natCast.mp (hg.trans (FaceOrbitGirth hd ρ σ hr hs hc))
    _ = σ.cycleType.sum := rfl
    _ = σ.support.card := σ.sum_cycleType
    _ = Fintype.card G.Dart := by rw [hfull, Finset.card_univ]
    _ = 2 * G.edgeFinset.card := G.dart_card_eq_twice_card_edges
