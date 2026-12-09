import Tablet.Preamble

-- [TABLET NODE: DrawingVertexClearance]
theorem DrawingVertexClearance {V : Type*} [Finite V] {G : SimpleGraph V}
    (p : V → ℝ × ℝ) (arc : G.Dart → ℝ → ℝ × ℝ) (hp : Function.Injective p)
    (hc : ∀ d, ContinuousOn (arc d) (Set.Icc 0 1))
    (h0 : ∀ d, arc d 0 = p d.fst) (h1 : ∀ d, arc d 1 = p d.snd)
    (hi : ∀ d t, t ∈ Set.Ioo 0 1 → ∀ x, arc d t ≠ p x) :
    ∃ r : V → ℝ, (∀ x, 0 < r x) ∧
      (∀ x y, x ≠ y → r x + r y < dist (p x) (p y)) ∧
      ∀ (x : V) (d : G.Dart) (t : ℝ), t ∈ Set.Icc 0 1 →
        (x = d.fst → 1 / 2 ≤ t) → (x = d.snd → t ≤ 1 / 2) →
        r x < dist (arc d t) (p x) := by
-- BODY
  classical
  let _ := Fintype.ofFinite V
  let J (x : V) (d : G.Dart) := Set.Icc (if x = d.fst then (1/2 : ℝ) else 0)
    (if x = d.snd then (1/2 : ℝ) else 1)
  have hJ {x d t} (ht : t ∈ J x d) :
      t ∈ Set.Icc (0 : ℝ) 1 ∧ (x = d.fst → 1/2 ≤ t) ∧ (x = d.snd → t ≤ 1/2) := by
    by_cases h : x = d.fst <;> by_cases h' : x = d.snd <;>
      simp [J, h, h'] at ht ⊢ <;> constructor <;> grind
  let bad (x : V) := (p '' ({x}ᶜ : Set V)) ∪ ⋃ d : G.Dart, arc d '' J x d
  have closed (x) : IsClosed (bad x) := by
    apply IsClosed.union ((Set.toFinite _).image p).isClosed
    apply isClosed_iUnion_of_finite
    intro d
    exact (isCompact_Icc.image_of_continuousOn ((hc d).mono fun _ ht => (hJ ht).1)).isClosed
  have avoids (x) : p x ∉ bad x := by
    rintro (⟨y, hy, h⟩ | h)
    · exact hy (hp h)
    · obtain ⟨d, t, ht, he⟩ := Set.mem_iUnion.mp h
      obtain ⟨ht01, hl, hr⟩ := hJ ht
      rcases eq_or_lt_of_le ht01.1 with ht0 | ht0
      · have h := hp ((h0 d).symm.trans (ht0.symm ▸ he))
        linarith [hl h.symm]
      rcases lt_or_eq_of_le ht01.2 with ht1 | ht1
      · exact hi d t ⟨ht0, ht1⟩ x he
      · have h := hp ((h1 d).symm.trans (ht1 ▸ he))
        linarith [hr h.symm]
  choose ε hε hball using fun x => Metric.isOpen_iff.mp (closed x).isOpen_compl _ (avoids x)
  have sep {x z} (hz : z ∈ bad x) : ε x ≤ dist z (p x) := by
    exact le_of_not_gt (fun h => hball x (Metric.mem_ball.mpr h) hz)
  refine ⟨fun x => ε x / 3, fun x => div_pos (hε x) (by norm_num), ?_, ?_⟩
  · intro x y hxy
    have h := sep (x := x) (Or.inl ⟨y, Ne.symm hxy, rfl⟩ : p y ∈ bad x)
    have h' := sep (x := y) (Or.inl ⟨x, hxy, rfl⟩ : p x ∈ bad y)
    rw [dist_comm] at h
    linarith [hε x]
  · intro x d t ht hl hr
    have hmem : t ∈ J x d := by
      by_cases h : x = d.fst <;> by_cases h' : x = d.snd <;> simp [J, h, h'] <;> grind
    have h := sep (Or.inr (Set.mem_iUnion.mpr ⟨d, t, hmem, rfl⟩) : arc d t ∈ bad x)
    linarith [hε x]
