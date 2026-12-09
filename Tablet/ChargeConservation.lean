import Tablet.FinalCharge

open scoped BigOperators

-- [TABLET NODE: ChargeConservation]
theorem ChargeConservation {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (∑ v, FinalCharge G v) = ∑ v, (6 * (G.degree v : ℤ) - 20) := by
-- BODY
  classical
  let send (u x : V) : ℤ :=
    (if G.degree x = 2 then 4 else 0) +
      (if ¬ LightVertex G u ∧ G.degree x = 3 then 1 else 0)
  have hbalance : (∑ v, ∑ u ∈ G.neighborFinset v, send u v) =
      ∑ v, ∑ u ∈ G.neighborFinset v, send v u := by
    simp_rw [G.neighborFinset_eq_filter, Finset.sum_filter]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun v _ =>
      Finset.sum_congr rfl fun u _ => by
        by_cases h : G.Adj u v
        · simp [h, h.symm]
        · have h' : ¬ G.Adj v u := fun huv => h huv.symm
          simp [h, h']
  change (∑ v, ((6 * (G.degree v : ℤ) - 20) +
    ∑ u ∈ G.neighborFinset v, (send u v - send v u))) = _
  calc
    _ = (∑ v, (6 * (G.degree v : ℤ) - 20)) +
        ((∑ v, ∑ u ∈ G.neighborFinset v, send u v) -
          (∑ v, ∑ u ∈ G.neighborFinset v, send v u)) := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    _ = _ := by rw [hbalance, sub_self, add_zero]
