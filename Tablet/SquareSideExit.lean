import Tablet.Preamble
import Mathlib.Analysis.Convex.Segment

open Metric

-- [TABLET NODE: SquareSideExit]
theorem SquareSideExit (c p : ℝ × ℝ) {r : ℝ} (hr : 0 < r) (hd : r < dist p c)
    (generic : |p.1-c.1| ≠ |p.2-c.2|) :
    let x := c + (r / dist p c) • (p - c)
    x ∈ segment ℝ c p ∧ x ∈ sphere c r ∧
      ∃ (u : ℝ × ℝ) (δ : ℝ), (u = (1,0) ∨ u = (0,1)) ∧ 0 < δ ∧
        ∀ a : ℝ, |a| ≤ δ → x + a • u ∈ sphere c r := by
-- BODY
  intro x
  let t := r / dist p c
  have ht : 0 < t := div_pos hr (hr.trans hd)
  have hx : x.1 - c.1 = t * (p.1-c.1) := by change c.1 + t*(p.1-c.1) - c.1 = _; ring
  have hy : x.2 - c.2 = t * (p.2-c.2) := by change c.2 + t*(p.2-c.2) - c.2 = _; ring
  have hnorm : dist x c = r := by
    change dist (c + t • (p-c)) c = r
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht,
      ← dist_eq_norm, div_mul_cancel₀ _ (hr.trans hd).ne']
  refine ⟨?_, hnorm, ?_⟩
  · rw [segment_eq_image']
    exact ⟨t, ⟨ht.le, (div_le_one (hr.trans hd)).mpr hd.le⟩, rfl⟩
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hnorm
  have diff : |x.1-c.1| ≠ |x.2-c.2| := by
    rw [hx, hy, abs_mul, abs_mul]
    exact fun h => generic (mul_left_cancel₀ (abs_ne_zero.mpr ht.ne') h)
  have room {a b s : ℝ} (h : |a-b| < r) (hs : |s| ≤ (r-|a-b|)/2) : |a+s-b| ≤ r := by
    have := abs_add_le (a-b) s
    rw [show a - b + s = a + s - b by ring] at this
    linarith
  rcases lt_or_gt_of_ne diff with h | h
  · rw [max_eq_right h.le] at hnorm
    refine ⟨(1,0), (r-|x.1-c.1|)/2, Or.inl rfl, by linarith, ?_⟩
    intro a ha
    change max |x.1 + a*1 - c.1| |x.2 + a*0 - c.2| = r
    simpa [hnorm] using max_eq_right (b := r) (room (h.trans_eq hnorm) ha)
  · rw [max_eq_left h.le] at hnorm
    refine ⟨(0,1), (r-|x.2-c.2|)/2, Or.inr rfl, by linarith, ?_⟩
    intro a ha
    change max |x.1 + a*0 - c.1| |x.2 + a*1 - c.2| = r
    simpa [hnorm] using max_eq_left (a := r) (room (h.trans_eq hnorm) ha)
