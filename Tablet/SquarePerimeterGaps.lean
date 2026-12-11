import Tablet.Preamble
import Mathlib.Order.Interval.Finset.Fin

-- [TABLET NODE: SquarePerimeterGaps]
theorem SquarePerimeterGaps {n : ℕ} (k : Fin (n+1) → ℝ) {P w : ℝ}
    (hw : 0 < w) (bounds : ∀ i, 0 < k i-w ∧ k i+w < P)
    (apart : ∀ {i j}, i < j → k i+w < k j-w) :
    let U (i : Fin (n+1)) := k (i+1)-w + (if i = Fin.last n then P else 0)
    let wrap (s : ℝ) := if s < P then s else s-P
    (∀ i, k i+w < U i ∧ wrap (k i+w) = k i+w ∧ wrap (U i) = k (i+1)-w ∧
      ∀ s ∈ Set.Ioo (k i+w) (U i), wrap s ∈ Set.Ico 0 P ∧
        ∀ j, wrap s ∉ Set.Icc (k j-w) (k j+w)) ∧
    (∀ s ∈ Set.Ico 0 P, (∃ i, s ∈ Set.Icc (k i-w) (k i+w)) ∨
      ∃ i y, y ∈ Set.Ioo (k i+w) (U i) ∧ wrap y = s) := by
-- BODY
  classical
  intro U wrap
  have idx (i : Fin (n+1)) (h : i ≠ Fin.last n) : (i+1).val = i.val+1 := by
    exact Fin.val_add_one_of_lt (Fin.lt_last_iff_ne_last.mpr h)
  have nonwrap (i : Fin (n+1)) (h : i ≠ Fin.last n) : i < i+1 :=
    Fin.lt_def.mpr (by rw [idx i h]; omega)
  have sep {i j : Fin (n+1)} (h : i ≤ j) : k i+w ≤ k j+w := by
    rcases h.lt_or_eq with h | rfl
    · linarith [apart h]
    · rfl
  have gapEnd (i) (h : i ≠ Fin.last n) : U i = k (i+1)-w := by simp [U, h]
  have lastEnd : U (Fin.last n) = k 0-w+P := by simp [U]
  constructor
  · intro i
    refine ⟨?_, if_pos (bounds i).2, ?_, ?_⟩
    · by_cases h : i = Fin.last n
      · subst i; rw [lastEnd]; linarith [(bounds (Fin.last n)).2, (bounds 0).1]
      · rw [gapEnd i h]; exact apart (nonwrap i h)
    · by_cases h : i = Fin.last n
      · subst i; rw [lastEnd]
        simp only [Fin.last_add_one, wrap, if_neg (by linarith [(bounds 0).1] :
          ¬ k 0-w+P < P), add_sub_cancel_right]
      · rw [gapEnd i h]; exact if_pos (by linarith [(bounds (i+1)).2])
    · rintro s ⟨lo,hi⟩
      constructor
      · dsimp only [wrap]
        split_ifs with h
        · exact ⟨by linarith [(bounds i).1],h⟩
        · refine ⟨by linarith, ?_⟩
          by_cases he : i = Fin.last n
          · subst i; rw [lastEnd] at hi; linarith [(bounds 0).2]
          · rw [gapEnd i he] at hi; linarith [(bounds (i+1)).2]
      intro j mem
      by_cases h : i = Fin.last n
      · subst i; rw [lastEnd] at hi
        by_cases hl : s < P
        · rw [show wrap s = s from if_pos hl] at mem
          exact (not_lt_of_ge (mem.2.trans (sep (Fin.le_last j)))) lo
        · rw [show wrap s = s-P from if_neg hl] at mem
          have hj := sep (Fin.zero_le j)
          linarith [mem.1]
      · rw [gapEnd i h] at hi
        have hl : s < P := by linarith [hi, (bounds (i+1)).2]
        rw [show wrap s = s from if_pos hl] at mem
        by_cases hj : j ≤ i
        · exact (not_lt_of_ge (mem.2.trans (sep hj))) lo
        · have ij := idx i h
          have h' : i+1 ≤ j := by apply Fin.le_def.mpr; change ¬ j.val ≤ i.val at hj; omega
          linarith [sep h', mem.1]
  · rintro s ⟨lo,hi⟩
    by_cases h : ∃ i, s ∈ Set.Icc (k i-w) (k i+w)
    · exact Or.inl h
    right
    have miss (i) : s < k i-w ∨ k i+w < s := by
      by_contra! bad
      exact h ⟨i,bad.1,bad.2⟩
    let before := Finset.univ.filter (fun i => k i+w < s)
    by_cases hb : before.Nonempty
    · let i := before.max' hb
      have left := (Finset.mem_filter.mp (Finset.max'_mem before hb)).2
      change k i+w < s at left
      refine ⟨i, s, ⟨left, ?_⟩, if_pos hi⟩
      by_cases he : i = Fin.last n
      · rw [he, lastEnd]; linarith [(bounds 0).1]
      · rw [gapEnd i he]
        refine (miss _).resolve_right fun lt => ?_
        have hh : i+1 ∈ before := Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt⟩
        exact (nonwrap i he).not_ge (Finset.le_max' _ _ hh)
    · have first : s < k 0-w := (miss 0).resolve_right fun lt =>
        hb ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt⟩⟩
      refine ⟨Fin.last n, s+P, ⟨by linarith [(bounds (Fin.last n)).2],
        by rw [lastEnd]; linarith⟩, ?_⟩
      simp [wrap, if_neg (by linarith : ¬s+P<P)]
