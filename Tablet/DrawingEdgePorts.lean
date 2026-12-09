import Tablet.Preamble

-- [TABLET NODE: DrawingEdgePorts]
theorem DrawingEdgePorts (c : ℝ → ℝ × ℝ) (hc : ContinuousOn c (Set.Icc 0 1))
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hu : ∀ t ∈ Set.Icc (1/2 : ℝ) 1, r < dist (c t) (c 0))
    (hv : ∀ t ∈ Set.Icc 0 (1/2 : ℝ), s < dist (c t) (c 1)) :
    ∃ a ∈ Set.Ioo 0 (1/2 : ℝ), ∃ b ∈ Set.Ioo (1/2 : ℝ) 1,
      dist (c a) (c 0) = r ∧ dist (c b) (c 1) = s ∧
      ∀ t ∈ Set.Ioo a b, r < dist (c t) (c 0) ∧ s < dist (c t) (c 1) := by
-- BODY
  let f (t : ℝ) := dist (c t) (c 0)
  let g (t : ℝ) := dist (c t) (c 1)
  have hf : ContinuousOn f (Set.Icc 0 1) :=
    continuous_dist.comp_continuousOn (hc.prodMk continuousOn_const)
  have hg : ContinuousOn g (Set.Icc 0 1) :=
    continuous_dist.comp_continuousOn (hc.prodMk continuousOn_const)
  have hf0 : f 0 = 0 := dist_self _
  have hg1 : g 1 = 0 := dist_self _
  have hf1 : r < f 1 := hu 1 (by constructor <;> norm_num)
  have hg0 : s < g 0 := hv 0 (by constructor <;> norm_num)
  let level (h : ℝ → ℝ) (z : ℝ) := Set.Icc 0 1 ∩ h ⁻¹' {z}
  have compact {h z} (hh : ContinuousOn h (Set.Icc (0 : ℝ) 1)) : IsCompact (level h z) :=
    isCompact_Icc.of_isClosed_subset (hh.preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_singleton) Set.inter_subset_left
  obtain ⟨x, hx, hx'⟩ := intermediate_value_Icc zero_le_one hf
    (show r ∈ Set.Icc (f 0) (f 1) by exact ⟨hf0.le.trans hr.le, hf1.le⟩)
  obtain ⟨y, hy, hy'⟩ := intermediate_value_Icc' zero_le_one hg
    (show s ∈ Set.Icc (g 1) (g 0) by exact ⟨hg1.le.trans hs.le, hg0.le⟩)
  obtain ⟨a, ⟨ha, (ha' : f a = r)⟩, hmax⟩ :=
    (compact (z := r) hf).exists_isGreatest ⟨x, hx, hx'⟩
  obtain ⟨b, ⟨hb, (hb' : g b = s)⟩, hmin⟩ :=
    (compact (z := s) hg).exists_isLeast ⟨y, hy, hy'⟩
  have hal : 0 < a := lt_of_le_of_ne ha.1 fun e => by rw [← e, hf0] at ha'; linarith
  have hbr : b < 1 := lt_of_le_of_ne hb.2 fun e => by rw [e, hg1] at hb'; linarith
  have har : a < 1/2 := lt_of_not_ge fun h => (hu a ⟨h, ha.2⟩).ne' ha'
  have hbl : 1/2 < b := lt_of_not_ge fun h => (hv b ⟨hb.1, h⟩).ne' hb'
  refine ⟨a, ⟨hal, har⟩, b, ⟨hbl, hbr⟩, ha', hb', ?_⟩
  intro t ht
  have ht01 : t ∈ Set.Icc (0 : ℝ) 1 := ⟨hal.le.trans ht.1.le, ht.2.le.trans hbr.le⟩
  constructor
  · by_contra! h
    obtain ⟨z, hz, he⟩ := intermediate_value_Icc ht01.2
      (hf.mono (Set.Icc_subset_Icc_left ht01.1))
      (show r ∈ Set.Icc (f t) (f 1) from ⟨h, hf1.le⟩)
    exact (ht.1.trans_le hz.1).not_ge (hmax ⟨⟨ht01.1.trans hz.1, hz.2⟩, he⟩)
  · by_contra! h
    obtain ⟨z, hz, he⟩ := intermediate_value_Icc' ht01.1
      (hg.mono (Set.Icc_subset_Icc_right ht01.2))
      (show s ∈ Set.Icc (g t) (g 0) from ⟨h, hg0.le⟩)
    exact (hz.2.trans_lt ht.2).not_ge (hmin ⟨⟨hz.1, hz.2.trans ht01.2⟩, he⟩)
