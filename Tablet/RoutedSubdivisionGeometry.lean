import Tablet.SubdivisionPiece
import Mathlib.Analysis.Normed.Module.Convex

open Set Metric

-- [TABLET NODE: RoutedSubdivisionGeometry]
theorem RoutedSubdivisionGeometry {V : Type*} {G : SimpleGraph V} (R : PolygonalEdgeRouting G)
    (n : G.edgeSet → ℕ) (hn : ∀ e, 0 < n e)
    (f : ∀ e, Fin (n e + 1) ↪ ℝ × ℝ)
    (tail : ∀ e, f e 0 ∈ sphere (R.point (R.orient e).fst) (R.radius (R.orient e).fst))
    (head : ∀ e, f e (Fin.last _) ∈ sphere (R.point (R.orient e).snd) (R.radius (R.orient e).snd))
    (core : ∀ e (i : Fin (n e)), segment ℝ (f e i.castSucc) (f e i.succ) ⊆ R.corridor e ∩
      {z | (z ∈ closedBall (R.point (R.orient e).fst) (R.radius (R.orient e).fst) → z = f e 0) ∧
           (z ∈ closedBall (R.point (R.orient e).snd) (R.radius (R.orient e).snd) → z = f e (Fin.last _))})
    (simple : ∀ e (i j : Fin (n e)), i ≠ j →
      ∀ z ∈ segment ℝ (f e i.castSucc) (f e i.succ) ∩ segment ℝ (f e j.castSucc) (f e j.succ),
        (z = f e i.castSucc ∨ z = f e i.succ) ∧ (z = f e j.castSucc ∨ z = f e j.succ)) :
    let pos : V ⊕ (Σ e, Fin (n e+1)) → ℝ × ℝ := Sum.elim R.point (fun k => f k.1 k.2)
    let ends (s : Σ e, Bool ⊕ Fin (n e)) := SubdivisionPiece R n s.1 s.2
    Function.Injective pos ∧ ∀ s t, s ≠ t →
      ∀ z ∈ segment ℝ (pos (ends s).1) (pos (ends s).2) ∩
        segment ℝ (pos (ends t).1) (pos (ends t).2),
        (z = pos (ends s).1 ∨ z = pos (ends s).2) ∧
        (z = pos (ends t).1 ∨ z = pos (ends t).2) := by
-- BODY
  classical
  intro pos ends
  let side (e : G.edgeSet) (i : Fin (n e)) := segment ℝ (f e i.castSucc) (f e i.succ)
  have touch (e) (k : Fin (n e+1)) : ∃ i, f e k ∈ side e i := by
    by_cases h : k.val < n e
    · let i : Fin (n e) := ⟨k.val, h⟩
      exact ⟨i, left_mem_segment ..⟩
    · have := hn e
      let i : Fin (n e) := ⟨k.val-1, by omega⟩
      have hk : k = i.succ := Fin.ext (by dsimp [i]; omega)
      exact ⟨i, hk ▸ right_mem_segment ..⟩
  have inU (e) (k : Fin (n e+1)) : f e k ∈ R.corridor e := by
    obtain ⟨i, hi⟩ := touch e k
    exact (core e i hi).1
  have clean (e) (i : Fin (n e)) (k) (hk : f e k ∈ side e i) :
      f e k = f e i.castSucc ∨ f e k = f e i.succ := by
    by_cases h : k.val < n e
    · let j : Fin (n e) := ⟨k.val, h⟩
      by_cases eq : i = j
      · subst i; exact Or.inl rfl
      · exact (simple e i j eq _ ⟨hk, left_mem_segment ..⟩).1
    · have := hn e
      let j : Fin (n e) := ⟨k.val-1, by omega⟩
      have hj : k = j.succ := Fin.ext (by dsimp [j]; omega)
      by_cases eq : i = j
      · subst i; exact Or.inr (congrArg (f e) hj)
      · exact (simple e i j eq _ ⟨hk, hj ▸ right_mem_segment ..⟩).1
  have contact {e i z} (hz : z ∈ side e i) {v}
      (hv : z ∈ closedBall (R.point v) (R.radius v)) :
      z ∈ sphere (R.point v) (R.radius v) ∧ ∃ k, z = f e k := by
    obtain ⟨hu, h₁, h₂⟩ := core e i hz
    by_cases a : v = (R.orient e).fst
    · subst v; rw [h₁ hv]; exact ⟨tail e, _, rfl⟩
    by_cases b : v = (R.orient e).snd
    · subst v; rw [h₂ hv]; exact ⟨head e, _, rfl⟩
    exact (disjoint_left.mp (R.avoids e v a b) hu hv).elim
  have center_ne (v e k) : R.point v ≠ f e k := by
    intro eq
    obtain ⟨i, hi⟩ := touch e k
    have hv := (contact hi (v := v) (eq ▸ mem_closedBall_self (R.positive v).le)).1
    rw [mem_sphere, ← eq, dist_self] at hv
    exact (R.positive v).ne hv
  have inj : Function.Injective pos := by
    rintro (v | ⟨e, k⟩) (w | ⟨d, l⟩) h
    · change R.point v = R.point w at h
      by_contra ne
      have sep := R.separate v w (fun eq => ne (congrArg Sum.inl eq))
      rw [h, dist_self] at sep
      linarith [R.positive v, R.positive w]
    · exact (center_ne v d l h).elim
    · exact (center_ne w e k h.symm).elim
    · change f e k = f d l at h
      by_cases eq : e = d
      · subst d; rw [(f e).injective h]
      · exact (disjoint_left.mp (R.disjoint_corridors eq) (inU e k) (h ▸ inU d l)).elim
  refine ⟨inj, ?_⟩
  let vtx (e) (b : Bool) := bif b then (R.orient e).snd else (R.orient e).fst
  let port (e) (b : Bool) : Fin (n e+1) := bif b then Fin.last _ else 0
  have onSphere (e b) : dist (f e (port e b)) (R.point (vtx e b)) = R.radius (vtx e b) := by
    cases b
    · exact tail e
    · exact head e
  have radial {c p z : ℝ × ℝ} {r : ℝ} (hr : 0 < r) (hp : dist p c = r)
      (hz : z ∈ segment ℝ c p) :
      z ∈ closedBall c r ∧ z = c + (dist z c / r) • (p - c) := by
    rw [segment_eq_image'] at hz
    obtain ⟨t, ht, rfl⟩ := hz
    have hd : dist (c + t • (p - c)) c = t * r := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1,
        ← dist_eq_norm, hp]
    exact ⟨hd.trans_le (mul_le_of_le_one_left hr.le ht.2), by rw [hd, mul_div_cancel_right₀ _ hr.ne']⟩
  have mixed {e b d i z}
      (hs : z ∈ segment ℝ (R.point (vtx e b)) (f e (port e b))) (hc : z ∈ side d i) :
      z = f e (port e b) ∧ (z = f d i.castSucc ∨ z = f d i.succ) := by
    obtain ⟨hb, heq⟩ := radial (R.positive _) (onSphere e b) hs
    obtain ⟨hd, k, hk⟩ := contact hc hb
    rw [mem_sphere] at hd
    refine ⟨?_, hk ▸ clean d i k (hk ▸ hc)⟩
    rw [hd, div_self (R.positive _).ne', one_smul, add_sub_cancel] at heq
    exact heq
  rintro ⟨e, b | i⟩ ⟨d, c | j⟩ ne z ⟨hs, ht⟩
  · obtain ⟨hb, h₁⟩ := radial (R.positive _) (onSphere e b) hs
    obtain ⟨hc, h₂⟩ := radial (R.positive _) (onSphere d c) ht
    by_cases h : vtx e b = vtx d c
    · rw [← h] at h₂
      by_cases hz : z = R.point (vtx e b)
      · exact ⟨Or.inl hz, Or.inl (hz.trans (congrArg R.point h))⟩
      have nz : dist z (R.point (vtx e b)) / R.radius (vtx e b) ≠ 0 :=
        div_ne_zero (dist_ne_zero.mpr hz) (R.positive _).ne'
      have eq := (smul_right_injective _ nz) (add_left_cancel (h₁.symm.trans h₂))
      have pp : f e (port e b) = f d (port d c) := sub_left_inj.mp eq
      by_cases ed : e = d
      · subst d
        cases b <;> cases c
        · exact (ne rfl).elim
        · exact ((R.orient e).adj.ne h).elim
        · exact ((R.orient e).adj.ne h.symm).elim
        · exact (ne rfl).elim
      · exact (disjoint_left.mp (R.disjoint_corridors ed) (inU e _) (pp ▸ inU d _)).elim
    · exact (disjoint_left.mp (closedBall_disjoint_closedBall (R.separate _ _ h)) hb hc).elim
  · obtain ⟨a, b'⟩ := mixed (e := e) (b := b) (d := d) (i := j) hs ht
    exact ⟨Or.inr a, b'⟩
  · obtain ⟨a, b'⟩ := mixed (e := d) (b := c) (d := e) (i := i) ht hs
    exact ⟨b', Or.inr a⟩
  · by_cases ed : e = d
    · subst d
      exact simple e i j (fun eq => ne (eq ▸ rfl)) z ⟨hs, ht⟩
    · exact (disjoint_left.mp (R.disjoint_corridors ed) (core e i hs).1 (core d j ht).1).elim
