import Tablet.Preamble
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.GroupTheory.Perm.Cycle.Factors

-- [TABLET NODE: ForestStripSeparateMarks]
theorem ForestStripSeparateMarks {W : Type*} [Finite W] [DecidableEq W] {H : SimpleGraph W}
    (ρ π : Equiv.Perm H.Dart) (tail : ∀ d, (ρ d).fst = d.fst)
    (S : Finset H.edgeSet)
    (step : ∀ d, π d = ρ (if (⟨d.edge,d.edge_mem⟩ : H.edgeSet) ∈ S then d.symm else d))
    (T : SimpleGraph W) (tree : T.IsAcyclic) (sub : ∀ e ∈ S, (e : Sym2 W) ∈ T.edgeSet)
    (d : H.Dart) (hd : T.Adj d.fst d.snd) (missing : (⟨d.edge,d.edge_mem⟩ : H.edgeSet) ∉ S) :
    ¬π.SameCycle d d.symm := by
-- BODY
  classical
  let _ := Fintype.ofFinite W
  let J := T.deleteEdges {d.edge}
  have one (a : H.Dart) : J.Reachable a.fst (π a).fst := by
    rw [step, tail]
    split
    · rename_i ha
      apply SimpleGraph.Adj.reachable
      refine SimpleGraph.deleteEdges_adj.mpr ⟨sub _ ha, ?_⟩
      exact fun eq => missing ((show (⟨a.edge,a.edge_mem⟩ : H.edgeSet) =
        ⟨d.edge,d.edge_mem⟩ from Subtype.ext eq) ▸ ha)
    · exact SimpleGraph.Reachable.refl _
  have path (m : ℕ) : J.Reachable d.fst ((π^m) d).fst := by
    induction m with
    | zero => exact SimpleGraph.Reachable.refl _
    | succ m ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact ih.trans (one _)
  intro same
  obtain ⟨m, _, _, hm⟩ := same.exists_pow_eq π
  have bridge := SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp tree hd
  exact SimpleGraph.isBridge_iff.mp bridge (hm ▸ path m : J.Reachable d.fst d.symm.fst)
