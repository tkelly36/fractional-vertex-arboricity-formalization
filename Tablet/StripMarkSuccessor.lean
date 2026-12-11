import Tablet.Preamble
import Mathlib.Analysis.Convex.Segment

-- [TABLET NODE: StripMarkSuccessor]
theorem StripMarkSuccessor {W : Type*} [DecidableEq W] {H : SimpleGraph W}
    (ρ : Equiv.Perm H.Dart) (coord : H.Dart → ℝ → ℝ × ℝ)
    (F : H.Dart → (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ)) (t b : H.Dart → ℝ) (w : ℝ)
    (ht : ∀ d, t d.symm = t d) (hb : ∀ d, b d.symm = -b d)
    (rev : ∀ d s a, F d.symm (1-s,a) = F d (s,a))
    (ends : ∀ d a, |a| ≤ w → F d (t d,b d*a) = coord d a) (hw : 0 < w) :
    let edge (d : H.Dart) : H.edgeSet := ⟨d.edge,d.edge_mem⟩
    ∃ π : Finset H.edgeSet → Equiv.Perm H.Dart, π ∅ = ρ ∧
      (∀ S d, π S d = ρ (if edge d ∈ S then d.symm else d)) ∧
      (∀ S d, let p := (t d,-(b d*w))
              let q := if edge d ∈ S then (1-t d,-(b d*w)) else (t d,b d*w)
              F d p = coord d (-w) ∧ F d q = coord (ρ.symm (π S d)) w ∧
              F d '' segment ℝ p q = segment ℝ (coord d (-w)) (coord (ρ.symm (π S d)) w)) ∧
      ∀ S d, edge d ∉ S → π (insert (edge d) S) = π S * Equiv.swap d d.symm := by
-- BODY
  classical
  intro edge
  have twin (d : H.Dart) : edge d.symm = edge d := Subtype.ext d.edge_symm
  let f (S : Finset H.edgeSet) (d : H.Dart) := if edge d ∈ S then d.symm else d
  have inv (S) (d) : f S (f S d) = d := by
    by_cases h : edge d ∈ S <;> simp [f, h, twin]
  let flip (S) : Equiv.Perm H.Dart := ⟨f S, f S, inv S, inv S⟩
  let π (S) : Equiv.Perm H.Dart := (flip S).trans ρ
  have step (S d) : π S d = ρ (f S d) := rfl
  refine ⟨π, Equiv.ext (fun d => by simp [step, f]), fun _ _ => rfl, ?_, ?_⟩
  · intro S d p q
    have left : F d p = coord d (-w) := by
      simpa [p] using ends d (-w) (by simp [abs_of_pos hw])
    have right : F d q = coord (ρ.symm (π S d)) w := by
      rw [step, ρ.symm_apply_apply]
      by_cases h : edge d ∈ S
      · simp only [q, f, h, if_true]
        have e := ends d.symm w (by simp [abs_of_pos hw])
        rw [ht, hb, neg_mul] at e
        rw [← rev d (1-t d), sub_sub_cancel]
        exact e
      · simpa [q, f, h] using ends d w (by simp [abs_of_pos hw])
    exact ⟨left, right, by rw [image_segment, left, right]⟩
  · intro S d hd
    apply Equiv.ext
    intro e
    rw [Equiv.Perm.mul_apply, step, step]
    apply congrArg ρ
    by_cases h : e = d
    · subst e; simp [f, twin, hd]
    by_cases h' : e = d.symm
    · subst e; simp [f, twin, hd]
    have ne : edge e ≠ edge d := fun eq =>
      ((SimpleGraph.dart_edge_eq_iff _ _).mp (congrArg Subtype.val eq)).elim h h'
    simp [f, Equiv.swap_apply_of_ne_of_ne h h', ne]
