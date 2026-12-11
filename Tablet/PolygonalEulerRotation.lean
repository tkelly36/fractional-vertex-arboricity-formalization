import Tablet.PolygonalEdgeRouting
import Tablet.RoutedChainClipping
import Tablet.SimplePolygonalChainExtraction
import Tablet.RoutedSubdivisionGraph
import Tablet.RoutedSubdivisionGeometry
import Tablet.CornerAvoidingFrame
import Tablet.StraightDrawingSquareContacts
import Tablet.StraightDrawingDisjointStrips
import Tablet.OrientedSquareContacts
import Tablet.SquareMarkRotation
import Tablet.SquarePerimeterGaps
import Tablet.SimpleSquarePerimeter
import Tablet.StripMarkSuccessor
import Tablet.ForestStripSeparateMarks
import Tablet.PolygonalRayCrossingParity
import Tablet.OrientedBoundarySplice
import Tablet.OrientedContourDartCycles
import Tablet.StripInsertionParity
import Tablet.StraightStripSkeletonClearance
import Tablet.SubdivisionContourTrace
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.GroupTheory.Perm.Cycle.Factors

-- [TABLET NODE: PolygonalEulerRotation]
theorem PolygonalEulerRotation {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (R : PolygonalEdgeRouting G)
    (hc : G.Connected) (he : Nonempty G.Dart) :
    ∃ ρ σ : Equiv.Perm G.Dart,
      (∀ v, ρ.IsCycleOn {d | d.fst = v}) ∧
      (∀ d, σ d = ρ d.symm) ∧
      Fintype.card V + σ.cycleFactorsFinset.card = G.edgeFinset.card + 2 := by
-- BODY
  classical
  have cores (e : G.edgeSet) :
      let u := (R.orient e).fst
      let v := (R.orient e).snd
      ∃ n : ℕ, 0 < n ∧ ∃ f : Fin (n+1) ↪ ℝ × ℝ,
        f 0 ∈ Metric.sphere (R.point u) (R.radius u) ∧
        f (Fin.last n) ∈ Metric.sphere (R.point v) (R.radius v) ∧
        (∀ i : Fin n, segment ℝ (f i.castSucc) (f i.succ) ⊆ R.corridor e ∩
          {z | (z ∈ Metric.closedBall (R.point u) (R.radius u) → z = f 0) ∧
               (z ∈ Metric.closedBall (R.point v) (R.radius v) → z = f (Fin.last n))}) ∧
        ∀ i j : Fin n, i ≠ j →
          ∀ z ∈ segment ℝ (f i.castSucc) (f i.succ) ∩ segment ℝ (f j.castSucc) (f j.succ),
            (z = f i.castSucc ∨ z = f i.succ) ∧ (z = f j.castSucc ∨ z = f j.succ) := by
    obtain ⟨a, b, ha, hb, chain⟩ := RoutedChainClipping R e
    have dis := Metric.closedBall_disjoint_closedBall
      (R.separate _ _ (R.orient e).adj.ne)
    have ne : a ≠ b := fun h => Set.disjoint_left.mp dis
      (Metric.sphere_subset_closedBall ha) (h ▸ Metric.sphere_subset_closedBall hb)
    obtain ⟨n, hn, f, rfl, rfl, hs, hi⟩ := SimplePolygonalChainExtraction ne chain
    exact ⟨n, hn, f, ha, hb, hs, hi⟩
  choose n hn f tail head core simple using cores
  let W := V ⊕ (Σ e, Fin (n e+1))
  let pos : W → ℝ × ℝ := Sum.elim R.point (fun k => f k.1 k.2)
  let I := Σ e, Bool ⊕ Fin (n e)
  let ends (s : I) := SubdivisionPiece R n s.1 s.2
  let seg (s : I) := segment ℝ (pos (ends s).1) (pos (ends s).2)
  let tip (s : I) (z : ℝ × ℝ) := z = pos (ends s).1 ∨ z = pos (ends s).2
  obtain ⟨H, edge, represented, connected, countH, paths⟩ := RoutedSubdivisionGraph R hc n
  obtain ⟨inj, meet⟩ := RoutedSubdivisionGeometry R n hn f tail head core simple
  have lookup (x y : W) (h : H.Adj x y) : ∃ s, (edge s).val = s(x,y) ∧
      segment ℝ (pos x) (pos y) = seg s ∧ ∀ z, tip s z → z = pos x ∨ z = pos y := by
    obtain ⟨s, hs⟩ := edge.surjective ⟨s(x,y), h⟩
    have eq : (edge s).val = s(x,y) := congrArg Subtype.val hs
    refine ⟨s, eq, ?_⟩
    rcases Sym2.eq_iff.mp ((represented s).symm.trans eq) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨rfl, fun _ h => h⟩
    · exact ⟨segment_symm .., fun _ h => h.symm⟩
  have embedded (x y a b : W) (hxy : H.Adj x y) (hab : H.Adj a b) (ne : s(x,y) ≠ s(a,b))
      (z : ℝ × ℝ) (hz : z ∈ segment ℝ (pos x) (pos y) ∩ segment ℝ (pos a) (pos b)) :
      (z = pos x ∨ z = pos y) ∧ (z = pos a ∨ z = pos b) := by
    obtain ⟨s, hs, eqs, ts⟩ := lookup _ _ hxy
    obtain ⟨t, ht, eqt, tt⟩ := lookup _ _ hab
    rw [eqs, eqt] at hz
    obtain ⟨h₁, h₂⟩ := meet s t (fun eq => ne (hs.symm.trans (eq ▸ ht))) z hz
    exact ⟨ts z h₁, tt z h₂⟩
  let _ : Nontrivial W := ⟨⟨.inl he.some.fst, .inl he.some.snd,
    fun eq => he.some.adj.ne (Sum.inl.inj eq)⟩⟩
  obtain ⟨t, A, hA, frame, generic⟩ := CornerAvoidingFrame (⟨pos, inj⟩ : W ↪ ℝ × ℝ)
  let q : W ↪ ℝ × ℝ := ⟨fun v => A (pos v), hA.comp inj⟩
  have transport (v w : W) :
      A '' segment ℝ (pos v) (pos w) = segment ℝ (q v) (q w) :=
    image_segment ℝ A.toAffineMap _ _
  have proper (v w i j : W) (hvw : H.Adj v w) (hij : H.Adj i j) (ne : s(v,w) ≠ s(i,j))
      (z : ℝ × ℝ) (hz : z ∈ segment ℝ (q v) (q w) ∩ segment ℝ (q i) (q j)) :
      (z = q v ∨ z = q w) ∧ (z = q i ∨ z = q j) := by
    rw [← transport, ← transport] at hz
    obtain ⟨⟨a, ha, rfl⟩, b, hb, eq⟩ := hz
    obtain rfl := hA eq
    obtain ⟨h₁, h₂⟩ := embedded v w i j hvw hij ne _ ⟨ha,hb⟩
    exact ⟨h₁.imp (congrArg A) (congrArg A), h₂.imp (congrArg A) (congrArg A)⟩
  obtain ⟨r, hr, separated, misses, x, axis, δ, hδ, exitFormula, exitSide,
    contactIntervals, disjointIntervals⟩ := StraightDrawingSquareContacts H connected q generic proper
  obtain ⟨ε, hε, narrow, stripCharts, stripSquareClear, stripDisjoint⟩ :=
    StraightDrawingDisjointStrips H q hr hδ axis separated misses
      (fun d e ne z hz => (proper _ _ _ _ d.adj e.adj ne z hz).1)
      (fun d => (exitSide d).2) (fun d a ha => exitFormula d ▸ contactIntervals d a ha)
  suffices contours : ∃ (ρ : Equiv.Perm G.Dart) (m : ℕ) (l : Fin m → ℕ)
      (trace : (Σ c, Fin (l c + 1)) ≃ G.Dart),
      (∀ v, ρ.IsCycleOn {d | d.fst = v}) ∧
      (∀ c i, trace ⟨c, i+1⟩ = ρ (trace ⟨c,i⟩).symm) ∧
      Nat.card W + m = Nat.card H.edgeSet + 2 by
    obtain ⟨ρ, m, l, trace, localOrder, step, count⟩ := contours
    obtain ⟨σ, hσ, card⟩ := OrientedContourDartCycles ρ
      (fun d => (localOrder d.fst).1.mapsTo (show d.fst = d.fst from rfl)) l trace step
    refine ⟨ρ, σ, localOrder, hσ, ?_⟩
    have balance : Nat.card W + Nat.card G.edgeSet = Nat.card V + Nat.card H.edgeSet := countH
    have result : Nat.card V + m = Nat.card G.edgeSet + 2 := by omega
    simpa only [card, Nat.card_eq_fintype_card, G.edgeFinset_card] using result
  let τ (d : H.Dart) := r / dist (q d.snd) (q d.fst)
  let z (d : H.Dart) := τ d • (q d.snd - q d.fst)
  have hτ (d : H.Dart) : τ d.symm = τ d := congrArg (r / ·) (dist_comm _ _)
  have opposite (d : H.Dart) : z d.symm = -z d := by
    change τ d.symm • (q d.fst - q d.snd) = - (τ d • (q d.snd - q d.fst))
    rw [hτ, ← neg_sub (q d.snd) (q d.fst), smul_neg]
  let F (d : H.Dart) : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ) := AffineMap.const ℝ _ (q d.fst) +
    ((LinearMap.fst ℝ ℝ ℝ).smulRight (q d.snd - q d.fst) +
      (LinearMap.snd ℝ ℝ ℝ).smulRight (axis d)).toAffineMap
  have chart (d : H.Dart) (s a : ℝ) :
      F d (s,a) = q d.fst + s • (q d.snd-q d.fst) + a • axis d := (add_assoc ..).symm
  have reverse (d : H.Dart) (s a : ℝ) : F d.symm (1-s,a) = F d (s,a) := by
    rw [chart, chart]; exact (stripCharts d).2.2.1 s a
  have parallel (d : H.Dart) : axis d.symm = axis d := by
    have h := reverse d 0 1
    simp only [chart, sub_zero, one_smul, zero_smul, add_zero] at h
    change q d.snd + (q d.fst-q d.snd) + axis d.symm = q d.fst + axis d at h
    rw [show q d.snd + (q d.fst-q d.snd) = q d.fst by abel] at h
    exact add_left_cancel h
  let w := ε/2
  have hw : 0 < w := half_pos hε
  obtain ⟨k,b,signs,back,perim⟩ := OrientedSquareContacts hr hw
    ((half_lt_self hε).trans_le narrow) z axis opposite parallel (fun d => (exitSide d).2)
    (fun d a ha => by
      have h := contactIntervals d a ha
      rw [Metric.mem_sphere, dist_eq_norm, exitFormula, add_assoc, add_sub_cancel_left] at h
      exact h)
  let coord (d : H.Dart) (a : ℝ) := q d.fst + SquareBoundaryPoint r (k d+a)
  have along (d : H.Dart) (a : ℝ) (ha : |a| ≤ w) :
      coord d a = x d + (b d*a) • axis d := by
    dsimp only [coord]
    rw [(perim d).2.2 a ha, ← add_assoc, exitFormula]
  have distinct (d e : H.Dart) (hf : d.fst = e.fst) (eq : k d = k e) : d = e := by
    apply x.injective
    have ce : coord d 0 = coord e 0 := by simp [coord, hf, eq]
    simpa only [along d 0 (by simpa using hw.le), along e 0 (by simpa using hw.le),
      mul_zero, zero_smul, add_zero] using ce
  have apart (d e : H.Dart) (hf : d.fst = e.fst) (lt : k d < k e) : k d+w < k e-w := by
    by_contra! touch
    let a := (k e-k d)/2
    have ha : |a| ≤ w := abs_le.mpr ⟨by dsimp [a]; linarith, by dsimp [a]; linarith⟩
    have hm (u : H.Dart) (j : ℝ) (hj : |j| ≤ w) :
        coord u j ∈ (fun s : ℝ => x u + s • axis u) '' Set.Icc (-δ) δ := by
      refine ⟨b u*j, abs_le.mp ?_, (along u j hj).symm⟩
      rcases signs u with h | h <;> simpa [h] using hj.trans ((half_lt_self hε).le.trans narrow)
    have eq : coord d a = coord e (-a) := by
      simp only [coord, hf, show k d+a = k e+-a by dsimp [a]; ring]
    exact Set.disjoint_left.mp (disjointIntervals (fun h => lt.ne (congrArg k h)))
      (hm d a ha) (eq ▸ hm e (-a) (by simpa using ha))
  let _ : Fintype W := Fintype.ofFinite W
  obtain ⟨len, marks, ρH, base, sorted, rotate, cyclic, initial⟩ :=
    SquareMarkRotation H (fun v => by
      obtain ⟨u, h⟩ := connected.preconnected.exists_adj_of_nontrivial v
      exact ⟨⟨(v,u),h⟩,rfl⟩) k distinct
  have gaps (v : W) {i j : Fin (len v+1)} (h : i < j) :
      k (marks ⟨v,i⟩)+w < k (marks ⟨v,j⟩)-w :=
    apart _ _ ((base ..).trans (base ..).symm) (sorted v h)
  let key (v : W) (i : Fin (len v+1)) := k (marks ⟨v,i⟩)
  let U (v : W) (i : Fin (len v+1)) :=
    key v (i+1)-w + (if i = Fin.last (len v) then 8*r else 0)
  let wrap (s : ℝ) := if s < 8*r then s else s-8*r
  let boundary (v : W) (s : ℝ) := q v + SquareBoundaryPoint r (wrap s)
  have arcs (v : W) := SquarePerimeterGaps (key v) hw (fun i =>
    ⟨(perim (marks ⟨v,i⟩)).1, (perim (marks ⟨v,i⟩)).2.1⟩) (gaps v)
  have interiorClear (v : W) (i : Fin (len v+1)) (s : ℝ) (hs : s ∈ Set.Ioo (key v i+w) (U v i))
      (j : Fin (len v+1)) (a : ℝ) (ha : |a| ≤ w) : boundary v s ≠ coord (marks ⟨v,j⟩) a := by
    as_aux_lemma =>
      obtain ⟨rangeS, out⟩ := ((arcs v).1 i).2.2.2 s hs
      obtain ⟨lo,hi⟩ := abs_le.mp ha
      have pos := (perim (marks ⟨v,j⟩)).1
      have top := (perim (marks ⟨v,j⟩)).2.1
      change 0 < key v j-w at pos
      change key v j+w < 8*r at top
      intro hit
      simp only [boundary, coord, base, add_right_inj] at hit
      have eq : wrap s = key v j+a := (SimpleSquarePerimeter hr).2.2.injOn rangeS
        (show key v j+a ∈ Set.Ico 0 (8*r) from ⟨by linarith, by linarith⟩) hit
      apply out j
      change wrap s ∈ Set.Icc (key v j-w) (key v j+w)
      rw [eq]; exact ⟨by linarith, by linarith⟩
  obtain ⟨π, empty, next, link, install⟩ := StripMarkSuccessor ρH coord F τ b w hτ back reverse
    (fun d a ha => by rw [chart, along d a ha, exitFormula]) hw
  let ed (d : H.Dart) : H.edgeSet := ⟨d.edge,d.edge_mem⟩
  have traceStep (S : Finset H.edgeSet) (d : H.Dart) :
      let p := (τ d,-(b d*w))
      let h := if ed d ∈ S then (1-τ d,-(b d*w)) else (τ d,b d*w)
      ∃ v i, marks ⟨v,i+1⟩ = π S d ∧
        F d p = coord d (-w) ∧ F d h = boundary v (key v i+w) ∧
        F d '' segment ℝ p h = segment ℝ (coord d (-w)) (boundary v (key v i+w)) ∧
        boundary v (U v i) = coord (π S d) (-w) := by
    as_aux_lemma =>
      intro p h
      obtain ⟨⟨v,i⟩, eq⟩ := marks.surjective (ρH.symm (π S d))
      have succ : marks ⟨v,i+1⟩ = π S d := by rw [← rotate, eq, ρH.apply_symm_apply]
      obtain ⟨_,low,high,_⟩ := (arcs v).1 i
      change wrap (key v i+w) = key v i+w at low
      change wrap (U v i) = key v (i+1)-w at high
      have lo : boundary v (key v i+w) = coord (ρH.symm (π S d)) w := by
        rw [← eq]; simp only [boundary, low, key, coord, base]
      have hi : boundary v (U v i) = coord (π S d) (-w) := by
        rw [← succ]; simp only [boundary, high, key, coord, base, sub_eq_add_neg]
      refine ⟨v,i,succ,(link S d).1,((link S d).2.1).trans lo.symm, ?_, hi⟩
      rw [lo]; exact (link S d).2.2
  let count (S : Finset H.edgeSet) := (π S).cycleFactorsFinset.card +
    (Finset.univ.filter fun d => π S d = d).card
  have baseCount : count ∅ = Fintype.card W := by simpa [count, empty] using initial
  have splice (S : Finset H.edgeSet) (d : H.Dart) (hd : ed d ∉ S) :
      ((π S).SameCycle d d.symm → count (insert (ed d) S) = count S + 1) ∧
      (¬(π S).SameCycle d d.symm → count S = count (insert (ed d) S) + 1) := by
    have eq : π (insert (ed d) S) = π S * Equiv.swap d d.symm := install S d hd
    simpa only [count, eq] using OrientedBoundarySplice (π S) d.symm_ne.symm
  have onto : Function.Surjective ed := by
    rintro ⟨⟨u,v⟩, h⟩
    exact ⟨⟨(u,v),h⟩,rfl⟩
  obtain ⟨T, sub, tree⟩ := connected.exists_isTree_le
  let inc := Set.embeddingOfSubset T.edgeSet H.edgeSet (SimpleGraph.edgeSet_mono sub)
  let B := Finset.univ.map inc
  have memTree (e : H.edgeSet) : e ∈ B ↔ e.val ∈ T.edgeSet := by
    constructor
    · intro h
      obtain ⟨f, _, rfl⟩ := Finset.mem_map.mp h
      exact f.prop
    · intro h
      exact Finset.mem_map.mpr ⟨⟨e.val,h⟩, Finset.mem_univ _, Subtype.ext rfl⟩
  have treeSize : B.card + 1 = Fintype.card W := by
    simpa [B, Nat.card_eq_fintype_card] using (SimpleGraph.isTree_iff_connected_and_card.mp tree).2
  have forestCount (S : Finset H.edgeSet) (subT : S ⊆ B) : count S + S.card = Fintype.card W := by
    as_aux_lemma =>
      induction S using Finset.induction_on with
      | empty => simpa using baseCount
      | @insert e S he ih =>
        obtain ⟨d,rfl⟩ := onto e
        have incl := Finset.insert_subset_iff.mp subT
        have diff := ForestStripSeparateMarks ρH (π S) (fun a => (cyclic a.fst).1.mapsTo rfl)
          S (next S) T tree.isAcyclic (fun a ha => (memTree a).mp (incl.2 ha))
          d ((memTree _).mp incl.1) he
        have dec := (splice S d he).2 diff
        rw [Finset.card_insert_of_notMem he]
        have := ih incl.2
        omega
  have treeCount : count B = 1 := by have := forestCount B (by rfl); omega
  suffices rest :
      (∀ S, B ⊆ S → ∀ d, ed d ∉ S → (π S).SameCycle d d.symm) ∧
      ∃ (ρ : Equiv.Perm G.Dart) (l : Fin (count Finset.univ) → ℕ)
        (trace : (Σ c, Fin (l c+1)) ≃ G.Dart),
        (∀ v, ρ.IsCycleOn {d | d.fst = v}) ∧
        (∀ c i, trace ⟨c,i+1⟩ = ρ (trace ⟨c,i⟩).symm) by
    obtain ⟨split, ρ, l, trace, localOrder, step⟩ := rest
    have after (U : Finset H.edgeSet) (hU : Disjoint U B) : count (U ∪ B) = U.card + 1 := by
      induction U using Finset.induction_on with
      | empty => simpa using treeCount
      | @insert e U he ih =>
        obtain ⟨d,rfl⟩ := onto e
        have hm := Finset.disjoint_insert_left.mp hU
        have fresh : ed d ∉ U ∪ B := by simpa using And.intro he hm.1
        rw [Finset.insert_union, (splice _ d fresh).1 (split _ Finset.subset_union_right d fresh),
          ih hm.2, Finset.card_insert_of_notMem he]
    refine ⟨ρ, _, l, trace, localOrder, step, ?_⟩
    have full := after Bᶜ (disjoint_compl_left_iff.mpr le_rfl)
    have union : Bᶜ ∪ B = Finset.univ := by
      apply Finset.ext
      intro e
      simp only [Finset.mem_union, Finset.mem_compl, Finset.mem_univ, iff_true]
      exact em' _
    rw [union] at full
    have total := Finset.card_compl_add_card B
    change Bᶜ.card + B.card = Fintype.card H.edgeSet at total
    change Nat.card W + count Finset.univ = Nat.card H.edgeSet + 2
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    clear * - full total treeSize
    omega
  constructor
  · intro S hB d fresh
    let S' := insert (ed d) S
    let raw (a : H.Dart) (p : ℝ × ℝ) := q a.fst + p.1 • (q a.snd - q a.fst) + p.2 • axis a
    have asRaw (a : H.Dart) : ⇑(F a) = raw a := funext fun p => chart a p.1 p.2
    let P (a : H.Dart) := F a '' (Set.Icc (τ a) (1-τ a) ×ˢ Set.Icc (-ε) ε)
    have tipSphere (a : H.Dart) (j : ℝ) (hj : j ∈ Set.Icc (-ε) ε) :
        F a (τ a,j) ∈ Metric.sphere (q a.fst) r := by
      change q a.fst + (τ a • (q a.snd-q a.fst) + j • axis a) ∈ _
      rw [← add_assoc,← exitFormula]
      exact contactIntervals a j ((abs_le.mpr hj).trans narrow)
    have outside (a : H.Dart) (v : W) : Disjoint (P a) (Metric.ball (q v) r) := by
      as_aux_lemma =>
        apply Set.disjoint_left.mpr
        rintro z ⟨⟨s,j⟩,⟨hs,hj⟩,rfl⟩ hb
        by_cases f : v = a.fst
        · subst v
          have eq := ((stripCharts a).2.2.2 _ hs _ hj).1.mp (Metric.ball_subset_closedBall
            (show raw a (s,j) ∈ _ from asRaw a ▸ hb))
          change s = τ a at eq
          subst s
          exact (Metric.mem_ball.mp hb).ne (tipSphere a j hj)
        by_cases g : v = a.snd
        · subst v
          have eq := ((stripCharts a).2.2.2 _ hs _ hj).2.mp (Metric.ball_subset_closedBall
            (show raw a (s,j) ∈ _ from asRaw a ▸ hb))
          change s = 1-τ a at eq
          subst s
          rw [← reverse a (1-τ a),sub_sub_cancel,← hτ] at hb
          exact (Metric.mem_ball.mp hb).ne (tipSphere a.symm j hj)
        exact Set.disjoint_left.mp (stripSquareClear a v f g)
          ⟨(s,j),⟨hs,hj⟩,(chart a s j).symm⟩ (Metric.ball_subset_closedBall hb)
    have disP (a e : H.Dart) (ne : a.edge ≠ e.edge) : Disjoint (P a) (P e) := by
      dsimp only [P]; rw [asRaw,asRaw]; exact stripDisjoint a e ne
    obtain ⟨foreign,sphereHit⟩ := StraightStripSkeletonClearance H q P outside disP misses
      (fun a s hs => ⟨(s,0),⟨hs,by exact ⟨by linarith, hε.le⟩⟩,by simp [chart]⟩)
    have clear (a e : H.Dart) (ne : a.edge ≠ e.edge) :
        Disjoint (F a '' (Set.Icc (τ a) (1-τ a) ×ˢ Set.Icc (-w) w))
          (segment ℝ (q e.fst) (q e.snd)) :=
      (foreign a e ne).mono_left (Set.image_mono (Set.prod_mono_right fun _ hj =>
        Set.Icc_subset_Icc (neg_le_neg (half_le_self hε.le)) (half_le_self hε.le) hj))
    have bdcont (v : W) : Continuous (boundary v) := by
      have h := SimpleSquarePerimeter hr
      apply continuous_const.add
      change Continuous (fun s => SquareBoundaryPoint r (if s < 8*r then s else s-8*r))
      simp only [apply_ite,lt_iff_not_ge,ite_not]
      exact (h.1.comp (continuous_id.sub continuous_const)).if_le h.1 continuous_const continuous_id
        (fun s hs => by change 8*r = s at hs; subst s; simpa using h.2.1.symm)
    have gap (a : H.Dart) := traceStep S' a
    obtain ⟨label,invariant,different⟩ := StripInsertionParity H T sub tree.connected q generic proper d
      (fun h => fresh (hB ((memTree _).mpr h))) S' (Finset.mem_insert_self ..)
      (fun e h => Finset.mem_insert_of_mem (hB ((memTree _).mpr h))) F τ b hw
      (fun e => ⟨div_pos hr (dist_pos.mpr (q.injective.ne e.adj.ne.symm)),(stripCharts e).1⟩)
      signs back hτ reverse (fun e => asRaw e ▸ (stripCharts e).2.1) (fun e s => by simp [chart]) clear (π S') (by
        intro a
        obtain ⟨v,i,_,_,lo,_,hi⟩ := gap a
        refine ⟨key v i+w,U v i,boundary v,((arcs v).1 i).1,(bdcont v).continuousOn,lo,
          hi.trans (link S' (π S' a)).1.symm,?_⟩
        intro s hs e hit
        have rangeS := (((arcs v).1 i).2.2.2 s hs).1
        have sph := (SimpleSquarePerimeter hr).2.2.mapsTo rangeS
        have norm : ‖SquareBoundaryPoint r (wrap s)‖ = r := by simpa [Metric.mem_sphere] using sph
        have onSq : boundary v s ∈ Metric.sphere (q v) r := by
          simpa only [boundary,Metric.mem_sphere,dist_eq_norm,add_sub_cancel_left] using norm
        obtain ⟨e',hv,eq⟩ := sphereHit v e _ onSq hit
        obtain ⟨⟨u,j⟩,rfl⟩ := marks.surjective e'
        obtain rfl : u = v := (base u j).symm.trans hv
        apply interiorClear u i s hs j 0 (by simpa using hw.le)
        rw [along _ 0 (by simpa using hw.le),mul_zero,zero_smul,add_zero,exitFormula]
        exact eq)
    have diff : ¬(π S').SameCycle d d.symm := by
      intro h
      obtain ⟨k,_,hk⟩ := h.exists_pow_eq'
      have iter (i : ℕ) : label ((π S' ^ i) d) = label d := by
        induction i with
        | zero => rfl
        | succ i ih => rw [pow_succ',Equiv.Perm.mul_apply,invariant,ih]
      exact different ((iter k).symm.trans (congrArg label hk))
    by_contra old
    have fwd := (splice S d fresh).2 old
    have undo := (OrientedBoundarySplice (π S') d.symm_ne.symm).2 diff
    have undoEq : π S' * Equiv.swap d d.symm = π S := by
      rw [show π S' = π S * Equiv.swap d d.symm from install S d fresh,Equiv.mul_swap_mul_self]
    dsimp only at undo
    rw [undoEq] at undo
    change count S' = count S + 1 at undo
    change count S = count S' + 1 at fwd
    omega
  · exact SubdivisionContourTrace R n H edge represented paths ρH (π Finset.univ) cyclic
      (fun a => by simpa using next Finset.univ a)
