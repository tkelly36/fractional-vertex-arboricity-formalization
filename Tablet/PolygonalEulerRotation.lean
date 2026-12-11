import Tablet.PolygonalEdgeRouting
import Tablet.RoutedChainClipping
import Tablet.SimplePolygonalChainExtraction
import Tablet.RoutedSubdivisionGraph
import Tablet.RoutedSubdivisionGeometry
import Tablet.CornerAvoidingFrame
import Tablet.StraightDrawingSquareContacts
import Tablet.StraightDrawingDisjointStrips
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
  classical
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
  choose n hn f tail head core simple using cores
  let W := V ⊕ (Σ e, Fin (n e+1))
  let pos : W → ℝ × ℝ := Sum.elim R.point (fun k => f k.1 k.2)
  let I := Σ e, Bool ⊕ Fin (n e)
  let ends (s : I) := SubdivisionPiece R n s.1 s.2
  let seg (s : I) := segment ℝ (pos (ends s).1) (pos (ends s).2)
  let tip (s : I) (z : ℝ × ℝ) := z = pos (ends s).1 ∨ z = pos (ends s).2
  obtain ⟨H, edge, represented, connected, countH, paths⟩ := RoutedSubdivisionGraph R hc n
  obtain ⟨inj, meet⟩ := RoutedSubdivisionGeometry R n hn f tail head core simple
  have lookup (x y : W) (h : H.Adj x y) : ∃ s, (edge s).val = s(x,y) ∧
      segment ℝ (pos x) (pos y) = seg s ∧ ∀ z, tip s z → z = pos x ∨ z = pos y := by
    obtain ⟨s, hs⟩ := edge.surjective ⟨s(x,y), h⟩
    have eq : (edge s).val = s(x,y) := congrArg Subtype.val hs
    refine ⟨s, eq, ?_⟩
    rcases Sym2.eq_iff.mp ((represented s).symm.trans eq) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨rfl, fun _ h => h⟩
    · exact ⟨segment_symm .., fun _ h => h.symm⟩
  have embedded (x y a b : W) (hxy : H.Adj x y) (hab : H.Adj a b) (ne : s(x,y) ≠ s(a,b))
      (z : ℝ × ℝ) (hz : z ∈ segment ℝ (pos x) (pos y) ∩ segment ℝ (pos a) (pos b)) :
      (z = pos x ∨ z = pos y) ∧ (z = pos a ∨ z = pos b) := by
    obtain ⟨s, hs, eqs, ts⟩ := lookup _ _ hxy
    obtain ⟨t, ht, eqt, tt⟩ := lookup _ _ hab
    rw [eqs, eqt] at hz
    obtain ⟨h₁, h₂⟩ := meet s t (fun eq => ne (hs.symm.trans (eq ▸ ht))) z hz
    exact ⟨ts z h₁, tt z h₂⟩
  let _ : Nontrivial W := ⟨⟨.inl he.some.fst, .inl he.some.snd,
    fun eq => he.some.adj.ne (Sum.inl.inj eq)⟩⟩
  obtain ⟨t, A, hA, frame, generic⟩ := CornerAvoidingFrame (⟨pos, inj⟩ : W ↪ ℝ × ℝ)
  let q : W ↪ ℝ × ℝ := ⟨fun v => A (pos v), hA.comp inj⟩
  have transport (v w : W) :
      A '' segment ℝ (pos v) (pos w) = segment ℝ (q v) (q w) :=
    image_segment ℝ A.toAffineMap _ _
  have proper (v w i j : W) (hvw : H.Adj v w) (hij : H.Adj i j) (ne : s(v,w) ≠ s(i,j))
      (z : ℝ × ℝ) (hz : z ∈ segment ℝ (q v) (q w) ∩ segment ℝ (q i) (q j)) :
      (z = q v ∨ z = q w) ∧ (z = q i ∨ z = q j) := by
    rw [← transport, ← transport] at hz
    obtain ⟨⟨a, ha, rfl⟩, b, hb, eq⟩ := hz
    obtain rfl := hA eq
    obtain ⟨h₁, h₂⟩ := embedded v w i j hvw hij ne _ ⟨ha,hb⟩
    exact ⟨h₁.imp (congrArg A) (congrArg A), h₂.imp (congrArg A) (congrArg A)⟩
  obtain ⟨r, hr, separated, misses, x, axis, δ, hδ, exitFormula, exitSide,
    contactIntervals, disjointIntervals⟩ := StraightDrawingSquareContacts H connected q generic proper
  obtain ⟨ε, hε, narrow, stripCharts, stripSquareClear, stripDisjoint⟩ :=
    StraightDrawingDisjointStrips H q hr hδ axis separated misses
      (fun d e ne z hz => (proper _ _ _ _ d.adj e.adj ne z hz).1)
      (fun d => (exitSide d).2) (fun d a ha => exitFormula d ▸ contactIntervals d a ha)
  suffices contours : ∃ (ρ : Equiv.Perm G.Dart) (m : ℕ) (l : Fin m → ℕ)
      (trace : (Σ c, Fin (l c + 1)) ≃ G.Dart),
      (∀ v, ρ.IsCycleOn {d | d.fst = v}) ∧
      (∀ c i, trace ⟨c, i+1⟩ = ρ (trace ⟨c,i⟩).symm) ∧
      Nat.card W + m = Nat.card H.edgeSet + 2 by
    obtain ⟨ρ, m, l, trace, localOrder, step, count⟩ := contours
    obtain ⟨σ, hσ, card⟩ := OrientedContourDartCycles ρ
      (fun d => (localOrder d.fst).1.mapsTo (show d.fst = d.fst from rfl)) l trace step
    refine ⟨ρ, σ, localOrder, hσ, ?_⟩
    have balance : Nat.card W + Nat.card G.edgeSet = Nat.card V + Nat.card H.edgeSet := countH
    have result : Nat.card V + m = Nat.card G.edgeSet + 2 := by omega
    simpa only [card, Nat.card_eq_fintype_card, G.edgeFinset_card] using result
  sorry
