import Tablet.Preamble

-- [TABLET NODE: NonbacktrackingWalkGirth]
theorem NonbacktrackingWalkGirth {V : Type*} {G : SimpleGraph V} {v : V}
    (w : G.Walk v v) (hpos : 0 < w.length)
    (hn : ∀ i, i + 2 ≤ w.length → w.getVert i ≠ w.getVert (i + 2)) :
    G.egirth ≤ w.length := by
-- BODY
  classical
  let repeatAt (k : ℕ) := 0 < k ∧ ∃ i, i + k ≤ w.length ∧ w.getVert i = w.getVert (i + k)
  have hex : ∃ k, repeatAt k := ⟨w.length, hpos, 0, by simp, by simp⟩
  let k := Nat.find hex
  obtain ⟨hk, i, hbound, heq⟩ : repeatAt k := Nat.find_spec hex
  have hthree : 3 ≤ k := by
    by_contra! h
    rcases (by omega : k = 1 ∨ k = 2) with h | h
    · rw [h] at heq
      exact (w.adj_getVert_succ (i := i) (by omega)).ne heq
    · rw [h] at heq
      exact hn i (by omega) heq
  let c : G.Walk (w.getVert i) (w.getVert i) :=
    ((w.drop i).take k).copy rfl ((w.drop_getVert i k).trans heq.symm)
  have hlen : c.length = k := by simp [c, inf_eq_left.mpr (by omega : k ≤ w.length - i)]
  have hvert (m : ℕ) (hm : m ≤ k) : c.getVert m = w.getVert (i + m) := by
    simp [c, inf_eq_right.mpr hm]
  have hcycle : c.IsCycle := by
    apply SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    refine ⟨(SimpleGraph.Walk.IsPath.getVert_injOn_iff _).mp ?_, hlen ▸ hthree⟩
    intro a ha b hb hab
    change a ≤ c.tail.length at ha
    change b ≤ c.tail.length at hb
    rw [SimpleGraph.Walk.length_tail, hlen] at ha hb
    rw [SimpleGraph.Walk.getVert_tail, SimpleGraph.Walk.getVert_tail,
      hvert _ (by omega), hvert _ (by omega)] at hab
    have noRepeat (a b : ℕ) (ha : a < b) (hb : b < k)
        (he : w.getVert (i + (a + 1)) = w.getVert (i + (b + 1))) : False := by
      apply Nat.find_min hex (show b - a < k by omega)
      refine ⟨by omega, i + (a + 1), by omega, ?_⟩
      rwa [show i + (a + 1) + (b - a) = i + (b + 1) by omega]
    rcases lt_trichotomy a b with h | h | h
    · exact (noRepeat a b h (by omega) hab).elim
    · exact h
    · exact (noRepeat b a h (by omega) hab.symm).elim
  exact (SimpleGraph.egirth_le_length hcycle).trans <|
    ENat.natCast_le_natCast.mpr (by omega)
