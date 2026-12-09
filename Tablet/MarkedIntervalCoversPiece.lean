import Tablet.Preamble
import Mathlib.Analysis.Convex.Between

open Set

-- [TABLET NODE: MarkedIntervalCoversPiece]
theorem MarkedIntervalCoversPiece {M : Set (ℝ × ℝ)} {s t p q a b z : ℝ × ℝ}
    (hp : p ∈ segment ℝ s t) (hq : q ∈ segment ℝ s t)
    (ha : a ∈ segment ℝ s t) (hb : b ∈ segment ℝ s t)
    (ham : a ∈ M) (hbm : b ∈ M)
    (piece : ∀ w ∈ M, w ∈ segment ℝ p q → w = p ∨ w = q)
    (hz : z ∈ segment ℝ p q ∩ segment ℝ a b) (hm : z ∉ M)
    (hzp : z ≠ p) (hzq : z ≠ q) : segment ℝ p q ⊆ segment ℝ a b := by
-- BODY
  by_cases hst : s = t
  · subst t
    simp only [segment_same, mem_singleton_iff] at hp hq ha hb
    simp [hp, hq, ha, hb]
  let L := AffineMap.lineMap (k := ℝ) s t
  have inj : Function.Injective L := AffineMap.lineMap_injective ℝ hst
  rw [segment_eq_image_lineMap] at hp hq ha hb
  obtain ⟨i, _, rfl⟩ := hp
  obtain ⟨j, _, rfl⟩ := hq
  obtain ⟨k, _, rfl⟩ := ha
  obtain ⟨l, _, rfl⟩ := hb
  have seg (c d : ℝ) : segment ℝ (L c) (L d) = L '' uIcc c d := by
    rw [← segment_eq_uIcc, image_segment]
  change z ∈ segment ℝ (L i) (L j) ∩ segment ℝ (L k) (L l) at hz
  rw [seg, seg] at hz
  obtain ⟨⟨v, hv, rfl⟩, hv'⟩ := hz
  replace hv' := inj.mem_set_image.mp hv'
  have ends (w : ℝ) (hw : L w ∈ M) (hw' : w ∈ uIcc i j) : w = i ∨ w = j :=
    (piece _ hw (by rw [seg]; exact mem_image_of_mem _ hw')).imp (fun h => inj h) (fun h => inj h)
  have hk := ends k ham
  have hl := ends l hbm
  have hi : v ≠ i := fun h => hzp (congrArg L h)
  have hj : v ≠ j := fun h => hzq (congrArg L h)
  have hkv : v ≠ k := fun h => hm (h ▸ ham : L v ∈ M)
  have hlv : v ≠ l := fun h => hm (h ▸ hbm : L v ∈ M)
  change segment ℝ (L i) (L j) ⊆ segment ℝ (L k) (L l)
  rw [seg, seg]
  apply image_mono
  intro x hx
  simp only [mem_uIcc] at *
  grind
