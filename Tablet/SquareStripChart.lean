import Tablet.Preamble
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Convex.Segment

open Metric Set

-- [TABLET NODE: SquareStripChart]
theorem SquareStripChart (c p u v : ℝ × ℝ) {r δ : ℝ}
    (hr : 0 < r) (hd : r+r < dist p c) (hδ : 0 < δ)
    (hu : u = (1,0) ∨ u = (0,1)) (hv : v = (1,0) ∨ v = (0,1))
    (left : ∀ a : ℝ, |a| ≤ δ → c + (r / dist p c) • (p-c) + a • u ∈ sphere c r)
    (right : ∀ a : ℝ, |a| ≤ δ → p + (r / dist p c) • (c-p) + a • v ∈ sphere p r) :
    let t := r / dist p c
    let F := fun z : ℝ × ℝ => c + z.1 • (p-c) + z.2 • u
    u = v ∧ t < 1-t ∧ Function.Injective F ∧
      ∀ s ∈ Icc t (1-t), ∀ a : ℝ, |a| ≤ δ →
        (F (s,a) ∈ closedBall c r ↔ s = t) ∧
        (F (s,a) ∈ closedBall p r ↔ s = 1-t) := by
-- BODY
  intro t F
  let D := dist p c
  have hD : 0 < D := by dsimp [D]; linarith
  have ht : t * D = r := div_mul_cancel₀ r hD.ne'
  have hgap : t < 1-t := by
    apply (mul_lt_mul_iff_left₀ hD).mp
    rw [sub_mul, one_mul, ht]
    change r+r < D at hd
    linarith
  obtain ⟨L, normL, hL⟩ := exists_dual_vector' ℝ (p-c)
  have align : L (p-c) = D := by simpa [D, dist_eq_norm] using hL
  have bound (x : ℝ × ℝ) : |L x| ≤ ‖x‖ := by
    simpa only [Real.norm_eq_abs, normL, one_mul] using L.le_opNorm x
  have endBound (a : ℝ) (ha : |a| ≤ δ) :
      |r + a * L u| ≤ r ∧ |-r + a * L v| ≤ r := by
    have hl := left a ha
    have hh := right a ha
    rw [mem_sphere, dist_eq_norm] at hl hh
    rw [add_assoc, add_sub_cancel_left] at hl hh
    have bl := (bound _).trans_eq hl
    have bh := (bound _).trans_eq hh
    have neg : L (c-p) = -D := by rw [← neg_sub p c, map_neg, align]
    simp only [map_add, map_smul, smul_eq_mul, align, neg] at bl bh
    change |t * D + a * L u| ≤ r at bl
    change |t * (-D) + a * L v| ≤ r at bh
    rw [ht] at bl
    rw [mul_neg, ht] at bh
    exact ⟨bl,bh⟩
  have ep := endBound δ (by rw [abs_of_pos hδ])
  have em := endBound (-δ) (by simp [abs_of_pos hδ])
  have zu : L u = 0 := by
    have hp := (abs_le.mp ep.1).2
    have hm := (abs_le.mp em.1).2
    apply (mul_eq_zero.mp (_ : δ * L u = 0)).resolve_left hδ.ne'
    linarith
  have zv : L v = 0 := by
    have hp := (abs_le.mp ep.2).1
    have hm := (abs_le.mp em.2).1
    apply (mul_eq_zero.mp (_ : δ * L v = 0)).resolve_left hδ.ne'
    linarith
  have notBoth (h₁ : L (1,0) = 0) (h₂ : L (0,1) = 0) : False := by
    have rep (z : ℝ × ℝ) : z = z.1 • (1,0) + z.2 • (0,1) := by ext <;> simp
    rw [rep (p-c), map_add, map_smul, map_smul, h₁, h₂] at align
    simp at align
    exact hD.ne align
  have uv : u = v := by
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · rfl
    · exact (notBoth zu zv).elim
    · exact (notBoth zv zu).elim
    · rfl
  have level (s a : ℝ) : L (F (s,a) - c) = s*D := by
    change L (c + s • (p-c) + a • u - c) = _
    simp only [map_sub, map_add, map_smul, smul_eq_mul, align, zu]
    ring
  refine ⟨uv, hgap, ?_, ?_⟩
  · rintro ⟨s,a⟩ ⟨k,b⟩ eq
    have h : s*D = k*D := (level s a).symm.trans ((eq ▸ level k b) : L (F (s,a)-c) = k*D)
    obtain rfl := mul_right_cancel₀ hD.ne' h
    have hab := add_left_cancel (show c + s • (p-c) + a • u = _ from eq)
    exact Prod.ext rfl (by
      rcases hu with rfl | rfl
      · simpa using congrArg Prod.fst hab
      · simpa using congrArg Prod.snd hab)
  · intro s hs a ha
    constructor
    · constructor
      · intro hz
        have h := (le_abs_self (L (F (s,a)-c))).trans (bound _)
        rw [level] at h
        rw [mem_closedBall, dist_eq_norm] at hz
        exact le_antisymm ((mul_le_mul_iff_left₀ hD).mp ((h.trans hz).trans_eq ht.symm)) hs.1
      · rintro rfl
        exact sphere_subset_closedBall (left a ha)
    · have back : L (F (s,a)-p) = s*D-D := by
        rw [show F (s,a)-p = (F (s,a)-c)-(p-c) by abel, map_sub, level, align]
      constructor
      · intro hz
        rw [mem_closedBall, dist_eq_norm] at hz
        have h := (abs_le.mp ((bound _).trans hz)).1
        rw [back] at h
        apply le_antisymm hs.2 ((mul_le_mul_iff_left₀ hD).mp ?_)
        rw [sub_mul, one_mul, ht]
        linarith
      · rintro rfl
        have hz := sphere_subset_closedBall (right a ha)
        change c + (1-t) • (p-c) + a • u ∈ _
        have id : c + (1-t) • (p-c) = p + t • (c-p) := by
          rw [sub_smul, one_smul, ← neg_sub p c, smul_neg]
          abel
        rw [id, uv]
        exact hz
