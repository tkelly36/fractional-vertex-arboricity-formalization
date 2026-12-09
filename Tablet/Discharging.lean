import Tablet.ChargeConservation

open scoped BigOperators

-- [TABLET NODE: Discharging]
theorem Discharging {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h : 3 * (∑ v, G.degree v) < 10 * Fintype.card V) :
    (∃ v, G.degree v ≤ 1) ∨
    (∃ u v, G.Adj u v ∧ G.degree u = 2 ∧ G.degree v = 2) ∨
    (∃ v, 3 ≤ G.degree v ∧ G.degree v ≤ 9 ∧ EffectiveDegree G v ≤ 2) ∨
    (∃ v a b, G.degree v = 3 ∧ G.Adj v a ∧ G.Adj v b ∧ a ≠ b ∧
      LightVertex G a ∧ LightVertex G b) := by
-- BODY
  classical
  have havg : 3 * (∑ w, (G.degree w : ℤ)) < 10 * (Fintype.card V : ℤ) := by
    exact_mod_cast h
  have htotal : (∑ w, FinalCharge G w) < 0 := by
    rw [ChargeConservation, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    omega
  obtain ⟨v, hv⟩ : ∃ v, FinalCharge G v < 0 := by
    by_contra! hn
    exact htotal.not_ge (Finset.sum_nonneg fun w _ => hn w)
  by_cases hsmall : ∃ w, G.degree w ≤ 1
  · exact Or.inl hsmall
  right
  have hmin (w : V) : 2 ≤ G.degree w := by
    have : ¬ G.degree w ≤ 1 := fun hw => hsmall ⟨w, hw⟩
    omega
  let N := G.neighborFinset v
  let d := G.degree v
  let r := (N.filter fun u => G.degree u = 2).card
  let e := EffectiveDegree G v
  have hcard : N.card = d := rfl
  have hfilters : (N.filter fun u => ¬ G.degree u = 2) =
      N.filter fun u => 3 ≤ G.degree u := by
    apply Finset.filter_congr
    intro u _
    have := hmin u
    omega
  have hpart : r + e = d := by
    have hp := N.card_filter_add_card_filter_not (fun u => G.degree u = 2)
    rw [hfilters] at hp
    exact hp
  let send (u w : V) : ℤ :=
    (if G.degree w = 2 then 4 else 0) +
      (if ¬ LightVertex G u ∧ G.degree w = 3 then 1 else 0)
  let inc := ∑ u ∈ N, send u v
  let out := ∑ u ∈ N, send v u
  have hneg : 6 * (d : ℤ) - 20 + (inc - out) < 0 := by
    change 6 * (d : ℤ) - 20 + (∑ u ∈ N, (send u v - send v u)) < 0 at hv
    rwa [Finset.sum_sub_distrib] at hv
  have hin : 0 ≤ inc := by
    apply Finset.sum_nonneg
    intro u _
    dsimp only [send]
    exact add_nonneg (by split <;> decide) (by split <;> decide)
  have hfour : (∑ u ∈ N, if G.degree u = 2 then (4 : ℤ) else 0) = 4 * r := by
    rw [← Finset.sum_filter]
    simp [r, mul_comm]
  have hout : out ≤ 4 * (r : ℤ) + e := by
    dsimp only [out, send]
    rw [Finset.sum_add_distrib, hfour]
    apply add_le_add_right
    calc
      _ ≤ ∑ u ∈ N, if ¬ G.degree u = 2 then (1 : ℤ) else 0 := by
        apply Finset.sum_le_sum
        intro u _
        split <;> rename_i hu
        · simp [hu.2]
        · split <;> decide
      _ = (e : ℤ) := by
        rw [Finset.sum_boole, hfilters]
        rfl
  have hlight (hl : LightVertex G v) : out = 4 * (r : ℤ) := by
    simpa [out, send, hl] using hfour
  have hdmin : 2 ≤ d := hmin v
  have hdmax : d ≤ 9 := by omega
  by_cases hd2 : d = 2
  · have hl : LightVertex G v := ⟨show e ≤ 3 by omega, show d ≤ 5 by omega⟩
    have hv2 : G.degree v = 2 := hd2
    have hi : inc = 8 := by simp [inc, send, hv2, hcard, hd2]
    have ho := hlight hl
    have hr : 0 < r := by omega
    obtain ⟨u, hu⟩ := Finset.card_pos.mp hr
    obtain ⟨hadj, hu2⟩ := Finset.mem_filter.mp hu
    exact Or.inl ⟨v, u, (G.mem_neighborFinset v u).mp hadj, hv2, hu2⟩
  right
  by_cases he : e ≤ 2
  · exact Or.inl ⟨v, show 3 ≤ d by omega, hdmax, he⟩
  -- With at least three effective neighbors, the transfer bound forces lightness.
  have hd5 : d ≤ 5 := by omega
  have he3 : e = 3 := by omega
  have hl : LightVertex G v := ⟨he3.le, hd5⟩
  have ho := hlight hl
  have hd3 : d = 3 := by omega
  have hv3 : G.degree v = 3 := hd3
  have hi : inc = ((N.filter fun u => ¬ LightVertex G u).card : ℤ) := by
    rw [Finset.natCast_card_filter]
    simp [inc, send, hv3]
  have hp := N.card_filter_add_card_filter_not (LightVertex G)
  rw [hcard] at hp
  have htwo : 1 < (N.filter (LightVertex G)).card := by omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp htwo
  obtain ⟨hva, hla⟩ := Finset.mem_filter.mp ha
  obtain ⟨hvb, hlb⟩ := Finset.mem_filter.mp hb
  exact Or.inr ⟨v, a, b, hv3, (G.mem_neighborFinset v a).mp hva,
    (G.mem_neighborFinset v b).mp hvb, hab, hla, hlb⟩
