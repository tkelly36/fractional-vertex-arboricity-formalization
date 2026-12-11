import Tablet.SquareBoundaryPoint
import Mathlib.Topology.Order.OrderClosed

open Set Metric

-- [TABLET NODE: SimpleSquarePerimeter]
theorem SimpleSquarePerimeter {r : ℝ} (hr : 0 < r) :
    Continuous (SquareBoundaryPoint r) ∧
    SquareBoundaryPoint r (8*r) = SquareBoundaryPoint r 0 ∧
    BijOn (SquareBoundaryPoint r) (Ico 0 (8*r)) (sphere 0 r) := by
-- BODY
  have glue {a : ℝ} {f g : ℝ → ℝ × ℝ} (hf : Continuous f) (hg : Continuous g) (eq : f a = g a) :
      Continuous (fun s => if s < a then f s else g s) := by
    simp only [lt_iff_not_ge, ite_not]
    exact hg.if_le hf continuous_const continuous_id (fun _ h => h ▸ eq.symm)
  have cont : Continuous (SquareBoundaryPoint r) := by
    unfold SquareBoundaryPoint
    apply glue (by fun_prop)
    · apply glue (by fun_prop)
      · apply glue (by fun_prop) (by fun_prop)
        exact Prod.ext (by ring) (by ring)
      · simp [show 4*r < 6*r by linarith]; constructor <;> ring
    · simp [show 2*r < 4*r by linarith]; constructor <;> ring
  refine ⟨cont, ?_, ?_, ?_, ?_⟩
  · simp [SquareBoundaryPoint, show ¬8*r < 2*r by linarith, show ¬8*r < 4*r by linarith,
      show ¬8*r < 6*r by linarith, show 0 < 2*r by linarith]; ring
  · rintro s ⟨h₀,h₁⟩
    rw [mem_sphere, dist_zero_right]
    change max |(SquareBoundaryPoint r s).1| |(SquareBoundaryPoint r s).2| = r
    unfold SquareBoundaryPoint
    split_ifs <;> dsimp <;> simp only [abs_neg, abs_of_pos hr, max_eq_left_iff,
      max_eq_right_iff, abs_le] <;> constructor <;> linarith
  · intro s hs t ht eq
    obtain ⟨s₀,s₁⟩ := hs
    obtain ⟨t₀,t₁⟩ := ht
    unfold SquareBoundaryPoint at eq
    split_ifs at eq <;> obtain ⟨h₁,h₂⟩ := Prod.mk.inj eq <;> linarith
  · rintro ⟨x,y⟩ hxy
    rw [mem_sphere, dist_zero_right] at hxy
    change max |x| |y| = r at hxy
    have hx := abs_le.mp ((le_max_left ..).trans_eq hxy)
    have hy := abs_le.mp ((le_max_right ..).trans_eq hxy)
    have sides : x = r ∨ x = -r ∨ y = r ∨ y = -r := by
      rcases max_eq_iff.mp hxy with h | h
      · rcases abs_eq_abs.mp (h.1.trans (abs_of_pos hr).symm) with h | h <;> tauto
      · rcases abs_eq_abs.mp (h.1.trans (abs_of_pos hr).symm) with h | h <;> tauto
    by_cases seam : x = -r ∧ y = -r
    · obtain ⟨rfl,rfl⟩ := seam
      exact ⟨0, ⟨le_rfl, by linarith⟩, by simp [SquareBoundaryPoint, show 0 < 2*r by linarith]⟩
    rcases sides with h | h | h | h
    case' inl => refine ⟨3*r+y, ⟨by linarith [hy.1], by linarith [hy.2]⟩, ?_⟩
    case' inr.inl =>
      refine ⟨7*r-y, ⟨by linarith [hy.2], by
        have : y ≠ -r := fun h' => seam ⟨h,h'⟩
        linarith [lt_of_le_of_ne hy.1 (Ne.symm this)]⟩, ?_⟩
    case' inr.inr.inl => refine ⟨5*r-x, ⟨by linarith [hx.2], by linarith [hx.1]⟩, ?_⟩
    case' inr.inr.inr => refine ⟨r+x, ⟨by linarith [hx.1], by linarith [hx.2]⟩, ?_⟩
    all_goals unfold SquareBoundaryPoint; split_ifs <;> apply Prod.ext <;> dsimp <;>
      linarith [hx.1,hx.2,hy.1,hy.2]
