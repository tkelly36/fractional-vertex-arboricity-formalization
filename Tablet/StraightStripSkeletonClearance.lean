import Tablet.Preamble
import Mathlib.Analysis.Convex.Segment

open Set Metric

-- [TABLET NODE: StraightStripSkeletonClearance]
theorem StraightStripSkeletonClearance {W : Type*} (H : SimpleGraph W) (q : W ↪ ℝ × ℝ)
    {r : ℝ} (P : H.Dart → Set (ℝ × ℝ))
    (outside : ∀ d v, Disjoint (P d) (ball (q v) r))
    (apart : ∀ d e : H.Dart, d.edge ≠ e.edge → Disjoint (P d) (P e))
    (miss : ∀ v i j, H.Adj i j → v ≠ i → v ≠ j →
      Disjoint (closedBall (q v) r) (segment ℝ (q i) (q j))) :
    let t (d : H.Dart) := r / dist (q d.snd) (q d.fst)
    let mid (d : H.Dart) (s : ℝ) := q d.fst + s • (q d.snd - q d.fst)
    (∀ d s, s ∈ Icc (t d) (1-t d) → mid d s ∈ P d) →
    (∀ d e : H.Dart, d.edge ≠ e.edge → Disjoint (P d) (segment ℝ (q e.fst) (q e.snd))) ∧
    ∀ v (e : H.Dart) z, z ∈ sphere (q v) r → z ∈ segment ℝ (q e.fst) (q e.snd) →
      ∃ a : H.Dart, a.fst = v ∧ z = mid a (t a) := by
-- BODY
  intro t mid core
  let D (d : H.Dart) := dist (q d.snd) (q d.fst)
  have pos (d : H.Dart) : 0 < D d := dist_pos.mpr (q.injective.ne d.adj.ne.symm)
  have rep (d : H.Dart) : segment ℝ (q d.fst) (q d.snd) = mid d '' Icc 0 1 := by
    rw [segment_eq_image']
  have radial (d) {s : ℝ} (hs : 0 ≤ s) : dist (mid d s) (q d.fst) = s * D d := by
    simp only [mid,D,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg hs]
  have rev (d : H.Dart) (s : ℝ) : mid d.symm (1-s) = mid d s := by
    change q d.snd + (1-s) • (q d.fst - q d.snd) = _
    dsimp [mid]
    module
  have eqD (d : H.Dart) : D d.symm = D d := dist_comm _ _
  constructor
  · intro d e ne
    apply Set.disjoint_left.mpr
    rw [rep]
    rintro _ hP ⟨s, hs, rfl⟩
    by_cases lo : s < t e
    · exact Set.disjoint_left.mp (outside d _) hP
        (show dist (mid e s) (q e.fst) < r by rw [radial e hs.1]; exact (lt_div_iff₀ (pos e)).mp lo)
    by_cases hi : 1-s < t e
    · apply Set.disjoint_left.mp (outside d e.snd) hP
      change dist (mid e s) (q e.symm.fst) < r
      rw [← rev, radial e.symm (sub_nonneg.mpr hs.2), eqD]
      exact (lt_div_iff₀ (pos e)).mp hi
    exact Set.disjoint_left.mp (apart d e ne) hP (core e s ⟨le_of_not_gt lo,by linarith⟩)
  · intro v e z hz he
    have atTail (d : H.Dart) (h : z ∈ segment ℝ (q d.fst) (q d.snd))
        (eq : v = d.fst) : z = mid d (t d) := by
      rw [rep] at h
      obtain ⟨s,hs,rfl⟩ := h
      have hd : dist (mid d s) (q d.fst) = r := eq ▸ hz
      rw [radial d hs.1] at hd
      exact congrArg (mid d) ((eq_div_iff (pos d).ne').mpr hd)
    by_cases a : v = e.fst
    · exact ⟨e,a.symm,atTail e he a⟩
    by_cases b : v = e.snd
    · exact ⟨e.symm,b.symm,atTail e.symm ((segment_symm ℝ (q e.fst) (q e.snd)) ▸ he) b⟩
    exact False.elim (Set.disjoint_left.mp (miss _ _ _ e.adj a b) (sphere_subset_closedBall hz) he)
