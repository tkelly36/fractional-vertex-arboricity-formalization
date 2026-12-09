import Tablet.Preamble
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Cycle.Basic

open Set Filter
open scoped Topology

-- [TABLET NODE: PolygonalRayCrossingParity]
theorem PolygonalRayCrossingParity {n : ℕ} (_hn : 3 ≤ n)
    (r : Equiv.Perm (Fin n)) (_hr : r.IsCycleOn univ) (h : Fin n → ℝ)
    (_hh : Function.Injective h) (X : Fin n → ℝ →ᵃ[ℝ] ℝ)
    (join : ∀ i, X i (h (r i)) = X (r i) (h (r i))) :
    let S := fun i (z : ℝ × ℝ) => z.2 ∈ uIcc (h i) (h (r i)) ∧ z.1 = X i z.2
    (∀ i j, i ≠ j → ∀ z, S i z → S j z → z.2 = h i ∨ z.2 = h (r i)) →
    ∃ χ : ℝ × ℝ → ZMod 2,
      (∀ z, (∀ i, ¬ S i z) → ∀ᶠ w in 𝓝 z, χ w = χ z) ∧
      ∀ i z, S i z → (∀ j, z.2 ≠ h j) →
        ∀ᶠ t in 𝓝[>] (0 : ℝ), χ (z.1-t,z.2) ≠ χ (z.1+t,z.2) := by
-- BODY
  classical
  dsimp only
  intro simple
  let A (i : Fin n) (y : ℝ) : ZMod 2 := if h i ≤ y then 1 else 0
  let K (i : Fin n) (z : ℝ × ℝ) : ZMod 2 := if z.1 < X i z.2 then 1 else 0
  let diff (i : Fin n) (y : ℝ) := A i y - A (r i) y
  let χ (z : ℝ × ℝ) := ∑ i, K i z * diff i z.2
  have freeze (i : Fin n) (z : ℝ × ℝ)
      (off : ¬ (z.2 ∈ uIcc (h i) (h (r i)) ∧ z.1 = X i z.2)) :
      ∀ᶠ w in 𝓝 z, K i w * diff i w.2 = K i z * diff i w.2 := by
    have cont : Continuous (fun w : ℝ × ℝ => X i w.2) :=
      (X i).continuous_of_finiteDimensional.comp continuous_snd
    rcases lt_trichotomy z.1 (X i z.2) with lt | eq | gt
    · filter_upwards [(isOpen_lt continuous_fst cont).mem_nhds lt] with w hw
      simp [K, lt, hw]
    · have hout : z.2 ∉ Icc (min (h i) (h (r i))) (max (h i) (h (r i))) :=
        fun hin => off ⟨hin, eq⟩
      have either : z.2 < min (h i) (h (r i)) ∨ max (h i) (h (r i)) < z.2 := by
        simpa only [mem_Icc, not_and_or, not_le] using hout
      rcases either with low | high
      · filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds low] with w hw
        have both := lt_min_iff.mp hw
        simp [diff, A, both.1.not_ge, both.2.not_ge]
      · filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds high] with w hw
        have both := max_lt_iff.mp hw
        simp [diff, A, both.1.le, both.2.le]
    · filter_upwards [(isOpen_lt cont continuous_fst).mem_nhds gt] with w hw
      simp [K, gt.not_gt, hw.not_gt]
  -- Sum the end of each oriented side at the vertex where the next side begins.
  have regroup (z : ℝ × ℝ) (y : ℝ) :
      ∑ i, K i z * diff i y = ∑ i, (K i z - K (r.symm i) z) * A i y := by
    simp only [diff, mul_sub, sub_mul, Finset.sum_sub_distrib]
    congr 1
    simpa only [Equiv.symm_apply_apply] using
      Equiv.sum_comp r (fun j => K (r.symm j) z * A j y)
  refine ⟨χ, ?_, ?_⟩
  · intro z off
    have vertex (i : Fin n) : ∀ᶠ w : ℝ × ℝ in 𝓝 z,
        (K i z - K (r.symm i) z) * A i w.2 = (K i z - K (r.symm i) z) * A i z.2 := by
      rcases lt_trichotomy z.2 (h i) with low | eq | high
      · filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds low] with w hw
        simp [A, low.not_ge, hw.not_ge]
      · have glue := join (r.symm i)
        rw [r.apply_symm_apply] at glue
        have cancel : K i z = K (r.symm i) z := by simp [K, eq, glue]
        simp [cancel]
      · filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds high] with w hw
        simp [A, high.le, hw.le]
    filter_upwards [eventually_all.mpr (fun i => freeze i z (off i)), eventually_all.mpr vertex]
      with w h₁ h₂
    calc
      χ w = ∑ i, K i z * diff i w.2 := Finset.sum_congr rfl (fun i _ => h₁ i)
      _ = ∑ i, (K i z - K (r.symm i) z) * A i w.2 := regroup ..
      _ = ∑ i, (K i z - K (r.symm i) z) * A i z.2 := Finset.sum_congr rfl (fun i _ => h₂ i)
      _ = χ z := (regroup ..).symm
  · intro i z onSide regular
    let left (t : ℝ) : ℝ × ℝ := (z.1-t,z.2)
    let right (t : ℝ) : ℝ × ℝ := (z.1+t,z.2)
    have tl : Tendsto left (𝓝[>] 0) (𝓝 z) := by
      have cont : Continuous left := (continuous_const.sub continuous_id).prodMk continuous_const
      simpa [left] using (cont.continuousAt (x := 0)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    have tr : Tendsto right (𝓝[>] 0) (𝓝 z) := by
      have cont : Continuous right := (continuous_const.add continuous_id).prodMk continuous_const
      simpa [right] using (cont.continuousAt (x := 0)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    have other (j : Fin n) : ∀ᶠ t in 𝓝[>] (0 : ℝ), j ≠ i →
        K j (left t) * diff j z.2 = K j (right t) * diff j z.2 := by
      by_cases eq : j = i
      · simp [eq]
      have off := freeze j z (fun hit =>
        (simple i j (Ne.symm eq) z onSide hit).elim (regular i) (regular (r i)))
      filter_upwards [tl.eventually off, tr.eventually off] with t hl hr
      exact fun _ => hl.trans hr.symm
    have changeAt : diff i z.2 ≠ 0 := by
      rcases mem_uIcc.mp onSide.1 with h₁ | h₂
      · simp [diff, A, h₁.1, (lt_of_le_of_ne h₁.2 (regular _)).not_ge]
      · simp [diff, A, h₂.1, (lt_of_le_of_ne h₂.2 (regular _)).not_ge]
    filter_upwards [self_mem_nhdsWithin, eventually_all.mpr other] with t ht hother
    have pos : 0 < t := ht
    have lhit : z.1-t < X i z.2 := by rw [← onSide.2]; linarith
    have rmiss : ¬ z.1+t < X i z.2 := by rw [← onSide.2]; linarith
    change (∑ j, K j (left t) * diff j z.2) ≠ ∑ j, K j (right t) * diff j z.2
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
      ← Finset.sum_erase_add _ (fun j => K j (right t) * diff j z.2) (Finset.mem_univ i)]
    have rest := Finset.sum_congr (s₁ := Finset.univ.erase i) rfl
      (fun j hj => hother j (Finset.ne_of_mem_erase hj))
    rw [rest]
    simpa [K, left, right, lhit, rmiss] using changeAt
