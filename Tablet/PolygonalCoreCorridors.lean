import Tablet.Preamble
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Connected.Clopen

-- [TABLET NODE: PolygonalCoreCorridors]
theorem PolygonalCoreCorridors {I : Type*} [Finite I]
    (K A : I → Set (ℝ × ℝ)) (hk : ∀ i, IsCompact (K i))
    (hc : ∀ i, IsPreconnected (K i)) (hd : Pairwise fun i j => Disjoint (K i) (K j))
    (ha : ∀ i, IsOpen (A i)) (hs : ∀ i, K i ⊆ A i) :
    ∃ U : I → Set (ℝ × ℝ), (Pairwise fun i j => Disjoint (U i) (U j)) ∧
      ∀ i, IsOpen (U i) ∧ K i ⊆ U i ∧ U i ⊆ A i ∧ ∀ x ∈ K i, ∀ y ∈ K i,
        Relation.ReflTransGen (fun a b => segment ℝ a b ⊆ U i) x y := by
-- BODY
  have sep : Pairwise fun i j => Disjoint (nhdsSet (K i)) (nhdsSet (K j)) :=
    fun i j hij => disjoint_nhdsSet_nhdsSet (hk i).isClosed (hk j).isClosed (hd hij)
  obtain ⟨B, hB, hdisj⟩ := sep.exists_mem_filter_basis_of_disjoint fun i => hasBasis_nhdsSet (K i)
  let U (i : I) := B i ∩ A i
  refine ⟨U, fun i j hij => (hdisj hij).mono Set.inter_subset_left Set.inter_subset_left, ?_⟩
  intro i
  have ho : IsOpen (U i) := (hB i).1.inter (ha i)
  have hKU : K i ⊆ U i := Set.subset_inter (hB i).2 (hs i)
  refine ⟨ho, hKU, Set.inter_subset_right, ?_⟩
  intro x hx y hy
  apply (hc i).induction₂' (Relation.ReflTransGen (fun a b => segment ℝ a b ⊆ U i)) _ _ hx hy
  · intro z hz
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp ho z (hKU hz)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds z hr)] with w hw
    have hz' := Metric.mem_ball_self (x := z) hr
    exact ⟨.single (((convex_ball z r).segment_subset hz' hw).trans hball),
      .single (((convex_ball z r).segment_subset hw hz').trans hball)⟩
  · exact fun _ _ _ _ _ _ hp hq => hp.trans hq
