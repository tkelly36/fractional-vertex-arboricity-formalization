import Tablet.SquareStripChart
import Mathlib.Topology.MetricSpace.Thickening

open Metric Set Filter
open scoped Topology

-- [TABLET NODE: StraightDrawingDisjointStrips]
theorem StraightDrawingDisjointStrips {W : Type*} [Finite W]
    (H : SimpleGraph W) (p : W ↪ ℝ × ℝ) {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    (u : H.Dart → ℝ × ℝ)
    (sep : ∀ v w, v ≠ w → r+r < dist (p v) (p w))
    (clearance : ∀ v i j, H.Adj i j → v ≠ i → v ≠ j →
      Disjoint (closedBall (p v) r) (segment ℝ (p i) (p j)))
    (noncross : ∀ d e : H.Dart, d.edge ≠ e.edge →
      ∀ z ∈ segment ℝ (p d.fst) (p d.snd) ∩ segment ℝ (p e.fst) (p e.snd),
        z = p d.fst ∨ z = p d.snd)
    (axis : ∀ d, u d = (1,0) ∨ u d = (0,1))
    (side : ∀ d (a : ℝ), |a| ≤ δ →
      p d.fst + (r / dist (p d.snd) (p d.fst)) • (p d.snd - p d.fst) + a • u d
        ∈ sphere (p d.fst) r) :
    let t (d : H.Dart) := r / dist (p d.snd) (p d.fst)
    let F (d : H.Dart) (z : ℝ × ℝ) := p d.fst + z.1 • (p d.snd - p d.fst) + z.2 • u d
    let P (d : H.Dart) (ε : ℝ) := F d '' (Icc (t d) (1-t d) ×ˢ Icc (-ε) ε)
    ∃ ε > (0 : ℝ), ε ≤ δ ∧
      (∀ d, t d < 1-t d ∧ Function.Injective (F d) ∧
        (∀ s a, F d.symm (1-s,a) = F d (s,a)) ∧
        ∀ s ∈ Icc (t d) (1-t d), ∀ a ∈ Icc (-ε) ε,
          (F d (s,a) ∈ closedBall (p d.fst) r ↔ s = t d) ∧
          (F d (s,a) ∈ closedBall (p d.snd) r ↔ s = 1-t d)) ∧
      (∀ d v, v ≠ d.fst → v ≠ d.snd → Disjoint (P d ε) (closedBall (p v) r)) ∧
      ∀ d e, d.edge ≠ e.edge → Disjoint (P d ε) (P e ε) := by
-- BODY
  classical
  let _ := Fintype.ofFinite W
  intro t F P
  have charts (d : H.Dart) := SquareStripChart (p d.fst) (p d.snd) (u d) (u d.symm)
    hr (sep _ _ d.adj.ne.symm) hδ (axis d) (axis d.symm) (side d) (by
      intro a ha
      rw [dist_comm (p d.snd)]
      exact side d.symm a ha)
  let mid (d : H.Dart) (s : ℝ) := p d.fst + s • (p d.snd - p d.fst)
  let K (d : H.Dart) := mid d '' Icc (t d) (1-t d)
  have compact (d) : IsCompact (K d) := isCompact_Icc.image (by dsimp [mid]; fun_prop)
  have pos (d) : 0 < t d := div_pos hr (dist_pos.mpr (p.injective.ne d.adj.ne.symm))
  have included (d) : K d ⊆ segment ℝ (p d.fst) (p d.snd) := by
    rw [segment_eq_image']
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨s, ⟨(pos d).le.trans hs.1, hs.2.trans (by linarith [pos d])⟩, rfl⟩
  have noCenter (d) {z} (hz : z ∈ K d) : z ≠ p d.fst ∧ z ≠ p d.snd := by
    obtain ⟨s, hs, rfl⟩ := hz
    have inj : Function.Injective (F d) := (charts d).2.2.1
    have base : F d (s,0) = mid d s := by simp [F, mid]
    have z₀ : F d (0,0) = p d.fst := by simp [F]
    have z₁ : F d (1,0) = p d.snd := by simp [F]
    constructor
    · intro h
      have e : s = 0 := congrArg Prod.fst (inj (base.trans (h.trans z₀.symm)))
      linarith [hs.1, pos d]
    · intro h
      have e : s = 1 := congrArg Prod.fst (inj (base.trans (h.trans z₁.symm)))
      linarith [hs.2, pos d]
  have dis (d e : H.Dart) (ne : d.edge ≠ e.edge) : Disjoint (K d) (K e) := by
    refine disjoint_left.mpr fun z hd he => ?_
    exact (noncross d e ne z ⟨included d hd, included e he⟩).elim (noCenter d hd).1 (noCenter d hd).2
  have tube (d w) : P d w ⊆ cthickening w (K d) := by
    rintro _ ⟨⟨s,a⟩, ⟨hs,ha⟩, rfl⟩
    apply mem_cthickening_of_dist_le _ (mid d s) w (K d) ⟨s,hs,rfl⟩
    have unit : ‖u d‖ = 1 := by
      rcases axis d with h | h <;> simp [h, Prod.norm_def]
    simpa [F, mid, dist_eq_norm, norm_smul, unit, Real.norm_eq_abs] using abs_le.mpr ha
  have obstacle : ∀ᶠ w in 𝓝 (0 : ℝ), ∀ (d : H.Dart) v, v ≠ d.fst → v ≠ d.snd →
      Disjoint (P d w) (closedBall (p v) r) := by
    apply eventually_all.mpr
    intro d
    apply eventually_all.mpr
    intro v
    by_cases h : v ≠ d.fst ∧ v ≠ d.snd
    · have separate := ((clearance v _ _ d.adj h.1 h.2).symm.mono_left (included d))
      obtain ⟨b,hb,wide⟩ := separate.exists_cthickenings (compact d) isClosed_closedBall
      filter_upwards [ge_mem_nhds hb] with w hw
      exact fun _ _ => wide.mono ((tube d w).trans (cthickening_mono hw _))
        (self_subset_cthickening _)
    · exact Eventually.of_forall fun _ a b => (h ⟨a,b⟩).elim
  have pairClear : ∀ᶠ w in 𝓝 (0 : ℝ), ∀ d e : H.Dart, d.edge ≠ e.edge →
      Disjoint (P d w) (P e w) := by
    apply eventually_all.mpr
    intro d
    apply eventually_all.mpr
    intro e
    by_cases h : d.edge ≠ e.edge
    · obtain ⟨b,hb,wide⟩ := (dis d e h).exists_cthickenings (compact d) (compact e).isClosed
      filter_upwards [ge_mem_nhds hb] with w hw
      exact fun _ => wide.mono ((tube d w).trans (cthickening_mono hw _))
        ((tube e w).trans (cthickening_mono hw _))
    · exact Eventually.of_forall fun _ a => (h a).elim
  have event := ((ge_mem_nhds hδ).and (obstacle.and pairClear)).filter_mono
    (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  have above : ∀ᶠ w in 𝓝[>] (0 : ℝ), 0 < w := self_mem_nhdsWithin
  obtain ⟨ε, hε, bound, avoid, apart⟩ := (above.and event).exists
  refine ⟨ε, hε, bound, fun d => ?_, avoid, apart⟩
  obtain ⟨rev, gap, inj, faces⟩ := charts d
  refine ⟨gap, inj, ?_, fun s hs a ha => faces s hs a ((abs_le.mpr ha).trans bound)⟩
  intro s a
  change p d.snd + (1-s) • (p d.fst-p d.snd) + a • u d.symm = _
  rw [← rev, sub_smul, one_smul, ← neg_sub (p d.snd) (p d.fst), smul_neg]
  dsimp [F]
  abel
