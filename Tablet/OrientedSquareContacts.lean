import Tablet.SquareBoundaryPoint

-- [TABLET NODE: OrientedSquareContacts]
theorem OrientedSquareContacts {W : Type*} {H : SimpleGraph W}
    {r δ w : ℝ} (hr : 0 < r) (hw : 0 < w) (hn : w < δ)
    (z u : H.Dart → ℝ × ℝ) (op : ∀ d, z d.symm = -z d)
    (parallel : ∀ d, u d.symm = u d) (axis : ∀ d, u d = (1,0) ∨ u d = (0,1))
    (side : ∀ d (a : ℝ), |a| ≤ δ → ‖z d + a • u d‖ = r) :
    ∃ k b : H.Dart → ℝ, (∀ d, b d = 1 ∨ b d = -1) ∧
      (∀ d, b d.symm = -b d) ∧
      ∀ d, 0 < k d - w ∧ k d + w < 8*r ∧
        ∀ a : ℝ, |a| ≤ w → SquareBoundaryPoint r (k d + a) = z d + (b d*a) • u d := by
-- BODY
  classical
  let k (d : H.Dart) := if u d = (1,0) then
    if (z d).2 < 0 then r+(z d).1 else 5*r-(z d).1
    else if 0 < (z d).1 then 3*r+(z d).2 else 7*r-(z d).2
  let b (d : H.Dart) : ℝ := if u d = (1,0) then
    if (z d).2 < 0 then 1 else -1
    else if 0 < (z d).1 then 1 else -1
  have classify (x y : ℝ) (span : ∀ a : ℝ, |a| ≤ δ → max |x+a| |y| = r) :
      -r < x-w ∧ x+w < r ∧ (y = -r ∨ y = r) := by
    have hδ := hw.trans hn
    have hl := (le_max_left ..).trans_eq (span (-δ) (by simp [abs_of_pos hδ]))
    have hh := (le_max_left ..).trans_eq (span δ (by simp [abs_of_pos hδ]))
    have L := (abs_le.mp hl).1
    have U := (abs_le.mp hh).2
    have h : |x| < r := abs_lt.mpr ⟨by linarith, by linarith⟩
    have h0 := span 0 (by simpa using hδ.le)
    rw [add_zero, max_eq_iff] at h0
    have hy : |y| = r := h0.elim (fun h' => (h.ne h'.1).elim) And.left
    have he := abs_eq_abs.mp (hy.trans (abs_of_pos hr).symm)
    exact ⟨by linarith, by linarith, he.symm⟩
  refine ⟨k, b, fun d => ?_, ?_, ?_⟩
  · dsimp [b]; split <;> split <;> simp
  · intro d
    rcases axis d with h | h
    · obtain ⟨_, _, hy⟩ := classify (z d).1 (z d).2 (fun a ha => by
        simpa [h, Prod.norm_def, Real.norm_eq_abs] using side d a ha)
      rcases hy with hy | hy <;> simp [b, parallel, op, h, hy, hr, hr.not_gt]
    · obtain ⟨_, _, hx⟩ := classify (z d).2 (z d).1 (fun a ha => by
        simpa [h, Prod.norm_def, Real.norm_eq_abs, max_comm] using side d a ha)
      rcases hx with hx | hx <;> simp [b, parallel, op, h, hx, hr, hr.not_gt]
  · intro d
    rcases axis d with h | h
    · obtain ⟨L,U,hy⟩ := classify (z d).1 (z d).2 (fun a ha => by
        simpa [h, Prod.norm_def, Real.norm_eq_abs] using side d a ha)
      rcases hy with hy | hy <;> simp [k, b, h, hy, hr, hr.not_gt]
      all_goals refine ⟨by linarith, by linarith, fun a ha => ?_⟩
      all_goals obtain ⟨lo,hi⟩ := abs_le.mp ha
      all_goals
        simp [SquareBoundaryPoint, *]
        split_ifs <;> apply Prod.ext <;> dsimp <;> linarith
    · obtain ⟨L,U,hx⟩ := classify (z d).2 (z d).1 (fun a ha => by
        simpa [h, Prod.norm_def, Real.norm_eq_abs, max_comm] using side d a ha)
      rcases hx with hx | hx <;> simp [k, b, h, hx, hr, hr.not_gt]
      all_goals refine ⟨by linarith, by linarith, fun a ha => ?_⟩
      all_goals obtain ⟨lo,hi⟩ := abs_le.mp ha
      all_goals
        simp [SquareBoundaryPoint, *]
        split_ifs <;> apply Prod.ext <;> dsimp <;> linarith
