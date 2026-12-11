import Tablet.Preamble
import Mathlib.Analysis.Convex.Segment

-- [TABLET NODE: CornerAvoidingFrame]
theorem CornerAvoidingFrame {W : Type*} [Finite W] (p : W ↪ ℝ × ℝ) :
    ∃ (t : ℝ) (A : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)), Function.Injective A ∧
      (∀ z, A z = (z.1 + t * z.2, z.2 - t * z.1)) ∧
      ∀ v w, v ≠ w → |(A (p v)).1 - (A (p w)).1| ≠ |(A (p v)).2 - (A (p w)).2| := by
-- BODY
  let a (v w : W) := (p v).1 - (p w).1 - ((p v).2 - (p w).2)
  let b (v w : W) := (p v).1 - (p w).1 + ((p v).2 - (p w).2)
  let bad (k : W × W × Bool) := bif k.2.2 then b k.1 k.2.1 / a k.1 k.2.1
    else -(a k.1 k.2.1) / b k.1 k.2.1
  obtain ⟨t, ht⟩ := (Set.finite_range bad).exists_notMem
  let A : (ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ := {
    toFun := fun z => (z.1 + t*z.2, z.2 - t*z.1)
    map_add' := fun _ _ => Prod.ext (by dsimp; ring) (by dsimp; ring)
    map_smul' := fun _ _ => Prod.ext (by dsimp; ring) (by dsimp; ring) }
  refine ⟨t, A, ?_, fun _ => rfl, ?_⟩
  · intro x y h
    have hx : x.1 + t*x.2 = y.1 + t*y.2 := congrArg Prod.fst h
    have hy : x.2 - t*x.1 = y.2 - t*y.1 := congrArg Prod.snd h
    have hn : 1 + t^2 ≠ 0 := by positivity
    have eq : (1+t^2)*(x.1-y.1) = 0 := by linear_combination hx - t*hy
    apply Prod.ext
    · exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left hn)
    · have := (mul_eq_zero.mp eq).resolve_left hn
      rw [sub_eq_zero.mp this] at hy
      linarith
  · intro v w h eq
    have notBoth (ha : a v w = 0) (hb : b v w = 0) : False := by
      dsimp [a, b] at ha hb
      exact h (p.injective (Prod.ext (by linarith) (by linarith)))
    rcases abs_eq_abs.mp eq with eq | eq
    · have e : a v w + t*b v w = 0 := by
        dsimp [A] at eq
        dsimp [a, b]
        linear_combination eq
      by_cases hb : b v w = 0
      · rw [hb, mul_zero, add_zero] at e; exact notBoth e hb
      · apply ht
        exact ⟨(v,w,false), (div_eq_iff hb).mpr (by linarith)⟩
    · have e : b v w - t*a v w = 0 := by
        dsimp [A] at eq
        dsimp [a, b]
        linear_combination eq
      by_cases ha : a v w = 0
      · rw [ha, mul_zero, sub_zero] at e; exact notBoth ha e
      · apply ht
        exact ⟨(v,w,true), (div_eq_iff ha).mpr (by linarith)⟩
