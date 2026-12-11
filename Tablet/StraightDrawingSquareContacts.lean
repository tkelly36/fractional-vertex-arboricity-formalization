import Tablet.SquareSideExit
import Mathlib.Analysis.Normed.Module.Convex

open Set Metric
universe u

-- [TABLET NODE: StraightDrawingSquareContacts]
theorem StraightDrawingSquareContacts {W : Type u} [Finite W] [Nontrivial W]
    (H : SimpleGraph W) (hc : H.Connected) (p : W ↪ ℝ × ℝ)
    (generic : ∀ v w, v ≠ w → |(p v).1-(p w).1| ≠ |(p v).2-(p w).2|)
    (proper : ∀ v w i j, H.Adj v w → H.Adj i j → s(v,w) ≠ s(i,j) →
      ∀ z ∈ segment ℝ (p v) (p w) ∩ segment ℝ (p i) (p j),
        (z = p v ∨ z = p w) ∧ (z = p i ∨ z = p j)) :
    ∃ r > (0 : ℝ), (∀ v w, v ≠ w → r+r < dist (p v) (p w)) ∧
      (∀ v i j, H.Adj i j → v ≠ i → v ≠ j →
        Disjoint (closedBall (p v) r) (segment ℝ (p i) (p j))) ∧
      ∃ (x : H.Dart ↪ ℝ × ℝ) (u : H.Dart → ℝ × ℝ) (δ : ℝ), 0 < δ ∧
        (∀ d, x d = p d.fst + (r / dist (p d.snd) (p d.fst)) • (p d.snd - p d.fst)) ∧
        (∀ d, x d ∈ segment ℝ (p d.fst) (p d.snd) ∧ (u d = (1,0) ∨ u d = (0,1))) ∧
        (∀ d (a : ℝ), |a| ≤ δ → x d + a • u d ∈ sphere (p d.fst) r) ∧
        Pairwise fun d e => Disjoint ((fun a : ℝ => x d + a • u d) '' Icc (-δ) δ)
          ((fun a : ℝ => x e + a • u e) '' Icc (-δ) δ) := by
-- BODY
  classical
  let _ := Fintype.ofFinite W
  have small {J : Type u} [Finite J] (b : J → ℝ) (hb : ∀ j, 0 < b j) :
      ∃ r > (0 : ℝ), ∀ j, r < b j := by
    let _ := Fintype.ofFinite J
    let S := insert (1 : ℝ) (Finset.univ.image b)
    have hS : S.Nonempty := Finset.insert_nonempty ..
    have pos : 0 < S.min' hS := by
      have hm := Finset.min'_mem S hS
      rcases Finset.mem_insert.mp hm with eq | h
      · rw [eq]; norm_num
      · obtain ⟨j, _, eq⟩ := Finset.mem_image.mp h
        exact eq ▸ hb j
    refine ⟨S.min' hS / 2, by positivity, fun j => ?_⟩
    have := Finset.min'_le S (b j) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
    linarith
  have spacing {J : Type u} [Finite J] (q : J ↪ ℝ × ℝ) :
      ∃ r > (0 : ℝ), ∀ i j, i ≠ j → r+r < dist (q i) (q j) := by
    let K := {k : J × J // k.1 ≠ k.2}
    obtain ⟨r, hr, h⟩ := small (J := K) (fun k => dist (q k.val.1) (q k.val.2)/2)
      (fun k => half_pos (dist_pos.mpr (q.injective.ne k.2)))
    exact ⟨r, hr, fun i j ne => by linarith [h ⟨(i,j), ne⟩]⟩
  have clearance (v i j) : ∃ ε > (0 : ℝ), H.Adj i j → v ≠ i → v ≠ j →
      Disjoint (ball (p v) ε) (segment ℝ (p i) (p j)) := by
    by_cases h : H.Adj i j ∧ v ≠ i ∧ v ≠ j
    · obtain ⟨w, hw⟩ := hc.preconnected.exists_adj_of_nontrivial v
      have distinct : s(v,w) ≠ s(i,j) := by
        intro eq
        rcases Sym2.eq_iff.mp eq with eq | eq
        · exact h.2.1 eq.1
        · exact h.2.2 eq.1
      have out : p v ∉ segment ℝ (p i) (p j) := by
        intro hm
        rcases (proper v w i j hw h.1 distinct _ ⟨left_mem_segment .., hm⟩).2 with eq | eq
        · exact h.2.1 (p.injective eq)
        · exact h.2.2 (p.injective eq)
      have closed : IsClosed (segment ℝ (p i) (p j)) := by
        rw [segment_eq_image']
        exact (isCompact_Icc.image (by fun_prop)).isClosed
      obtain ⟨ε, hε, sub⟩ := Metric.isOpen_iff.mp closed.isOpen_compl (p v) out
      exact ⟨ε, hε, fun _ _ _ => disjoint_left.mpr fun _ hz hm => sub hz hm⟩
    · exact ⟨1, zero_lt_one, fun a b c => (h ⟨a,b,c⟩).elim⟩
  choose ε hε clear using clearance
  obtain ⟨r₀, hr₀, bound⟩ := small (J := W × W × W) (fun k => ε k.1 k.2.1 k.2.2)
    (fun k => hε _ _ _)
  obtain ⟨s, hs, gap⟩ := spacing p
  let r := min s r₀
  have hr := lt_min hs hr₀
  have sep (v w) (ne : v ≠ w) : r+r < dist (p v) (p w) :=
    (add_le_add (min_le_left ..) (min_le_left ..)).trans_lt (gap _ _ ne)
  refine ⟨r, hr, sep, fun v i j hij vi vj =>
    (clear v i j hij vi vj).mono_left (closedBall_subset_ball
      ((min_le_right ..).trans_lt (bound (v,i,j)))), ?_⟩
  let x (d : H.Dart) := p d.fst + (r / dist (p d.snd) (p d.fst)) • (p d.snd - p d.fst)
  have len (d : H.Dart) : r < dist (p d.snd) (p d.fst) := by
    have := sep _ _ d.adj.ne.symm
    change 0 < r at hr
    linarith
  have localExit (d : H.Dart) := SquareSideExit (p d.fst) (p d.snd) hr (len d)
    (generic _ _ d.adj.ne.symm)
  have seg (d) : x d ∈ segment ℝ (p d.fst) (p d.snd) := (localExit d).1
  have sphereMem (d) : x d ∈ sphere (p d.fst) r := (localExit d).2.1
  have inj : Function.Injective x := by
    intro d e eq
    by_cases hf : d.fst = e.fst
    · by_contra ne
      have dne : d.edge ≠ e.edge := by
        intro same
        rcases Sym2.eq_iff.mp same with q | q
        · exact ne (SimpleGraph.Dart.ext _ _ (Prod.ext q.1 q.2))
        · exact e.adj.ne (hf.symm.trans q.1)
      obtain left | right := (proper _ _ _ _ d.adj e.adj dne _ ⟨seg d, eq ▸ seg e⟩).1
      · have hs' := sphereMem d
        rw [mem_sphere, left, dist_self] at hs'
        exact hr.ne hs'
      · have hs' := sphereMem d
        rw [mem_sphere, right] at hs'
        exact (len d).ne hs'.symm
    · exact (disjoint_left.mp (closedBall_disjoint_closedBall (sep _ _ hf))
        (sphere_subset_closedBall (sphereMem d)) (eq ▸ sphere_subset_closedBall (sphereMem e))).elim
  choose u η axis pos side using fun d => (localExit d).2.2
  obtain ⟨δ₀, hδ₀, short⟩ := small η pos
  obtain ⟨σ, hσ, apart⟩ := spacing (⟨x,inj⟩ : H.Dart ↪ ℝ × ℝ)
  let δ := min σ δ₀
  refine ⟨⟨x, inj⟩, u, δ, lt_min hσ hδ₀, fun _ => rfl, fun d => ⟨seg d, axis d⟩,
    fun d a ha => side d a (ha.trans ((min_le_right ..).trans (short d).le)), ?_⟩
  have contains (d : H.Dart) :
      (fun a : ℝ => x d + a • u d) '' Icc (-δ) δ ⊆ closedBall (x d) σ := by
    rintro _ ⟨a, ha, rfl⟩
    have ha' : |a| ≤ σ := (abs_le.mpr ha).trans (min_le_left ..)
    have unit : ‖u d‖ = 1 := by
      rcases axis d with h | h <;> simp [h, Prod.norm_def]
    simpa [mem_closedBall, dist_eq_norm, norm_smul, unit, Real.norm_eq_abs] using ha'
  exact fun d e ne => (closedBall_disjoint_closedBall (apart _ _ ne)).mono (contains d) (contains e)
