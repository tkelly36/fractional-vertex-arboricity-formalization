import Tablet.InducedPlanarGirth
import Tablet.PlanarFaceBound

open scoped BigOperators

-- [TABLET NODE: PlanarSparse]
theorem PlanarSparse {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hp : PlaneDrawable G) (hg : 5 ≤ G.egirth)
    (hd : ∀ v, 2 ≤ G.degree v) :
    3 * (∑ v, G.degree v) < 10 * Fintype.card V := by
-- BODY
  classical
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite _
  let e : V ≃ (Σ C : G.ConnectedComponent, C.supp) :=
    { toFun := fun v => ⟨G.connectedComponentMk v, ⟨v, rfl⟩⟩
      invFun := fun x => x.2.val
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨C, v, hv⟩
        change G.connectedComponentMk v = C at hv
        subst C
        rfl }
  have hcomp (C : G.ConnectedComponent) :
      3 * (∑ v : C.supp, G.degree v.val) < 10 * Fintype.card C.supp := by
    have hdeg (v : C.supp) : (G.induce C.supp).degree v = G.degree v.val :=
      G.degree_induce_of_neighborSet_subset fun _ h => C.mem_supp_of_adj_mem_supp v.property h
    obtain ⟨hplanar, hgirth⟩ := InducedPlanarGirth C.supp hp hg
    obtain ⟨f, hEuler, hface⟩ := PlanarFaceBound hplanar hgirth C.connected_toSimpleGraph
      (fun v => (hdeg v).symm ▸ hd v.val)
    have hsum := (G.induce C.supp).sum_degrees_eq_twice_card_edges
    simp only [hdeg] at hsum
    omega
  have hcard := Fintype.card_congr e
  rw [Fintype.card_sigma] at hcard
  have hsum : (∑ v : V, G.degree v) = ∑ C : G.ConnectedComponent, ∑ v : C.supp, G.degree v.val := by
    rw [← Fintype.sum_sigma']
    exact Fintype.sum_equiv e _ _ fun _ => rfl
  rw [hcard, hsum, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun C _ => hcomp C
