import Tablet.PlaneDrawable
import Tablet.PolygonalEdgeRouting
import Tablet.DrawingVertexClearance
import Tablet.DrawingEdgePorts
import Tablet.PolygonalCoreCorridors

-- [TABLET NODE: PlaneDrawingRouting]
theorem PlaneDrawingRouting {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hp : PlaneDrawable G) : Nonempty (PolygonalEdgeRouting G) := by
-- BODY
  classical
  obtain ⟨p, arc, pinj, hedge, hdisj⟩ := hp
  let c (d : G.Dart) := arc d.fst d.snd
  have hc (d : G.Dart) : ContinuousOn (c d) (Set.Icc 0 1) := (hedge _ _ d.adj).1
  have h0 (d : G.Dart) : c d 0 = p d.fst := (hedge _ _ d.adj).2.2.1
  have h1 (d : G.Dart) : c d 1 = p d.snd := (hedge _ _ d.adj).2.2.2.1
  obtain ⟨r, hr, hsep, hfar⟩ := DrawingVertexClearance p c pinj hc h0 h1 (by
    intro d t ht x he
    exact Set.disjoint_left.mp (hedge _ _ d.adj).2.2.2.2 ⟨t, ht, rfl⟩ ⟨x, he.symm⟩)
  have rep (e : G.edgeSet) : ∃ d : G.Dart, d.edge = e.val := by
    rcases e with ⟨⟨u, v⟩, he⟩
    exact ⟨⟨(u,v), he⟩, rfl⟩
  choose D hD using rep
  have segmentPorts (d : G.Dart) :=
    DrawingEdgePorts (c d) (hc d) (hr d.fst) (hr d.snd) (by
      intro t ht
      rw [h0]
      exact hfar _ _ _ ⟨by linarith [ht.1], ht.2⟩ (fun _ => ht.1)
        (fun h => (d.fst_ne_snd h).elim)) (by
      intro t ht
      rw [h1]
      exact hfar _ _ _ ⟨ht.1, by linarith [ht.2]⟩ (fun h => (d.snd_ne_fst h).elim)
        (fun _ => ht.2))
  choose a ha b hb hpa hpb _ using fun e => segmentPorts (D e)
  let J (e : G.edgeSet) := Set.Icc (a e) (b e)
  have hab (e) : a e ≤ b e := (ha e).2.le.trans (hb e).1.le
  have hJ (e) : J e ⊆ Set.Ioo 0 1 :=
    fun _ ht => ⟨(ha e).1.trans_le ht.1, ht.2.trans_lt (hb e).2⟩
  let K (e : G.edgeSet) := c (D e) '' J e
  have cont (e) : ContinuousOn (c (D e)) (J e) :=
    (hc _).mono ((hJ e).trans Set.Ioo_subset_Icc_self)
  have disj : Pairwise fun i j => Disjoint (K i) (K j) := by
    intro i j hij
    apply Disjoint.mono (Set.image_mono (hJ i)) (Set.image_mono (hJ j))
    apply hdisj _ _ _ _ (D i).adj (D j).adj
    intro he
    apply hij
    apply Subtype.ext
    rw [← hD, ← hD]
    exact (G.dart_edge_eq_mk'_iff' (d := D i)).mpr he
  let obstacle (e : G.edgeSet) := ⋃ v : {v : V // v ≠ (D e).fst ∧ v ≠ (D e).snd},
    Metric.closedBall (p v) (r v)
  have obsClosed (e) : IsClosed (obstacle e) := isClosed_iUnion_of_finite fun _ => Metric.isClosed_closedBall
  have miss (e) : K e ⊆ (obstacle e)ᶜ := by
    rintro z ⟨t, ht, rfl⟩ hz
    obtain ⟨v, hv⟩ := Set.mem_iUnion.mp hz
    exact (hfar v (D e) t (Set.Ioo_subset_Icc_self (hJ e ht))
      (fun h => (v.property.1 h).elim) (fun h => (v.property.2 h).elim)).not_ge hv
  obtain ⟨U, hU, chain⟩ := PolygonalCoreCorridors K (fun e => (obstacle e)ᶜ)
    (fun e => isCompact_Icc.image_of_continuousOn (cont e))
    (fun e => isPreconnected_Icc.image _ (cont e)) disj (fun e => (obsClosed e).isOpen_compl) miss
  refine ⟨{ point := p, radius := r, positive := hr, separate := hsep, orient := D,
            represents := hD, corridor := U, isOpen_corridor := fun e => (chain e).1,
            disjoint_corridors := hU, avoids := ?_,
            ports := fun e => (c (D e) (a e), c (D e) (b e)),
            tail_port := fun e => by simpa only [h0] using hpa e,
            head_port := fun e => by simpa only [h1] using hpb e, chain := ?_ }⟩
  · intro e v hfirst hsecond
    exact Set.disjoint_left.mpr fun z hz hz' =>
      (chain e).2.2.1 hz (Set.mem_iUnion.mpr ⟨⟨v, hfirst, hsecond⟩, hz'⟩)
  · intro e
    exact (chain e).2.2.2 _ ⟨a e, Set.left_mem_Icc.mpr (hab e), rfl⟩
      _ ⟨b e, Set.right_mem_Icc.mpr (hab e), rfl⟩
