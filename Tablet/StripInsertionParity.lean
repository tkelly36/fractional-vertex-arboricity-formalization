import Tablet.FundamentalPolygonParity
import Mathlib.Topology.Connected.TotallyDisconnected

open Set Filter
open scoped Topology

-- [TABLET NODE: StripInsertionParity]
theorem StripInsertionParity {W : Type*} [Finite W] [DecidableEq W]
    (H T : SimpleGraph W) (sub : T ≤ H) (conn : T.Connected) (q : W ↪ ℝ × ℝ)
    (generic : ∀ v w, v ≠ w → |(q v).1 - (q w).1| ≠ |(q v).2 - (q w).2|)
    (proper : ∀ v w i j, H.Adj v w → H.Adj i j → s(v,w) ≠ s(i,j) →
      ∀ z ∈ segment ℝ (q v) (q w) ∩ segment ℝ (q i) (q j),
        (z = q v ∨ z = q w) ∧ (z = q i ∨ z = q j))
    (d : H.Dart) (missing : ¬T.Adj d.fst d.snd) (S : Finset H.edgeSet)
    (inserted : (⟨d.edge,d.edge_mem⟩ : H.edgeSet) ∈ S)
    (installed : ∀ e : H.Dart, T.Adj e.fst e.snd → (⟨e.edge,e.edge_mem⟩ : H.edgeSet) ∈ S)
    (F : H.Dart → (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ)) (t b : H.Dart → ℝ) {w : ℝ} (hw : 0 < w)
    (lengths : ∀ e, 0 < t e ∧ t e < 1-t e) (signs : ∀ e, b e = 1 ∨ b e = -1)
    (opposite : ∀ e, b e.symm = -b e) (equalTime : ∀ e, t e.symm = t e)
    (reverse : ∀ e s a, F e.symm (1-s,a) = F e (s,a))
    (inj : ∀ e, Function.Injective (F e))
    (center : ∀ e s, F e (s,0) = q e.fst + s • (q e.snd - q e.fst))
    (clear : ∀ e f : H.Dart, e.edge ≠ f.edge →
      Disjoint (F e '' (Icc (t e) (1-t e) ×ˢ Icc (-w) w)) (segment ℝ (q f.fst) (q f.snd)))
    (π : Equiv.Perm H.Dart) :
    let start (a : H.Dart) := (t a,-(b a*w))
    let finish (a : H.Dart) := if (⟨a.edge,a.edge_mem⟩ : H.edgeSet) ∈ S then (1-t a,-(b a*w))
      else (t a,b a*w)
    (∀ a, ∃ (lo hi : ℝ) (g : ℝ → ℝ × ℝ), lo < hi ∧ ContinuousOn g (Icc lo hi) ∧
      F a (finish a) = g lo ∧ g hi = F (π a) (start (π a)) ∧
      ∀ s ∈ Ioo lo hi, ∀ e : H.Dart, g s ∉ segment ℝ (q e.fst) (q e.snd)) →
    ∃ label : H.Dart → ZMod 2, (∀ a, label (π a) = label a) ∧ label d ≠ label d.symm := by
-- BODY
  classical
  intro start finish gap
  obtain ⟨χ, locally,cross⟩ := FundamentalPolygonParity H T sub conn q generic proper d missing
  let free (z : ℝ × ℝ) := ∀ e : H.Dart, (⟨e.edge,e.edge_mem⟩ : H.edgeSet) ∈ S →
    z ∉ segment ℝ (q e.fst) (q e.snd)
  have constOn (K : Set (ℝ × ℝ)) (hc : IsPreconnected K) (hf : ∀ z ∈ K, free z)
      {x y : ℝ × ℝ} (hx : x ∈ K) (hy : y ∈ K) : χ x = χ y := by
    let _ : TopologicalSpace (ZMod 2) := ⊥
    let _ : DiscreteTopology (ZMod 2) := ⟨rfl⟩
    have cont : ContinuousOn χ K := by
      intro z hz
      have eq : χ =ᶠ[𝓝 z] (fun _ => χ z) := locally z (hf z hz d inserted) fun v u h =>
        hf z hz ⟨(v,u),sub h⟩ (installed _ h)
      exact (tendsto_const_nhds.congr' eq.symm).mono_left nhdsWithin_le_nhds
    exact (hc.image χ cont).subsingleton (mem_image_of_mem χ hx) (mem_image_of_mem χ hy)
  have own (a : H.Dart) : segment ℝ (q a.fst) (q a.snd) =
      (fun s : ℝ => F a (s,0)) '' Icc 0 1 := by simp only [center,segment_eq_image']
  have safe (a : H.Dart) {s j : ℝ} (hs : s ∈ Icc (t a) (1-t a)) (hj : j ∈ Icc (-w) w)
      (off : (⟨a.edge,a.edge_mem⟩ : H.edgeSet) ∈ S → j ≠ 0) : free (F a (s,j)) := by
    intro e he hit
    by_cases eq : a.edge = e.edge
    · have ee : (⟨a.edge,a.edge_mem⟩ : H.edgeSet) = ⟨e.edge,e.edge_mem⟩ := Subtype.ext eq
      have nz := off (ee ▸ he)
      have h : F a (s,j) ∈ segment ℝ (q a.fst) (q a.snd) := by
        rcases (SimpleGraph.dart_edge_eq_iff _ _).mp eq with rfl | rfl
        · exact hit
        · exact segment_symm ℝ (q e.fst) (q e.snd) ▸ hit
      rw [own] at h
      obtain ⟨s',_,eq'⟩ := h
      exact nz (congrArg Prod.snd ((inj a eq').symm))
    · exact Set.disjoint_left.mp (clear a e eq) ⟨(s,j),⟨hs,hj⟩,rfl⟩ hit
  have tip (a : H.Dart) : b a*w ∈ Icc (-w) w ∧ -(b a*w) ∈ Icc (-w) w ∧ -(b a*w) ≠ 0 := by
    rcases signs a with eq | eq <;> simp [eq,hw.ne',neg_le_self hw.le]
  let K (a : H.Dart) := if (⟨a.edge,a.edge_mem⟩ : H.edgeSet) ∈ S then
    Icc (t a) (1-t a) ×ˢ {-(b a*w)} else {t a} ×ˢ Icc (-w) w
  have carrier (a) : IsPreconnected (F a '' K a) ∧ start a ∈ K a ∧ finish a ∈ K a ∧
      ∀ z ∈ F a '' K a, free z := by
    have ht := (lengths a).2.le
    have c : Continuous (F a) := (F a).continuous_of_finiteDimensional
    dsimp only [K,finish,start]
    split_ifs with h
    · refine ⟨(isPreconnected_Icc.prod isPreconnected_singleton).image _ c.continuousOn,
        ⟨⟨le_rfl,ht⟩,rfl⟩,⟨⟨ht,le_rfl⟩,rfl⟩,?_⟩
      rintro _ ⟨⟨s,j⟩,⟨hs,hj⟩,rfl⟩
      obtain rfl : j = -(b a*w) := hj
      exact safe a hs (tip a).2.1 (fun _ => (tip a).2.2)
    · refine ⟨(isPreconnected_singleton.prod isPreconnected_Icc).image _ c.continuousOn,
        ⟨rfl,(tip a).2.1⟩,⟨rfl,(tip a).1⟩,?_⟩
      rintro _ ⟨⟨s,j⟩,⟨hs,hj⟩,rfl⟩
      obtain rfl : s = t a := hs
      exact safe a ⟨le_rfl,ht⟩ hj (fun hm => (h hm).elim)
  refine ⟨fun a => χ (F a (start a)), ?_, ?_⟩
  · intro a
    obtain ⟨c,hs,he,hf⟩ := carrier a
    obtain ⟨lo,hi,g,lt,cg,low,high,miss⟩ := gap a
    have ag : ∀ z ∈ g '' Icc lo hi, free z := by
      rintro _ ⟨s,⟨sl,sh⟩,rfl⟩
      rcases sl.eq_or_lt with rfl | sl
      · exact low ▸ hf _ (mem_image_of_mem _ he)
      rcases sh.eq_or_lt with rfl | sh
      · rw [high]
        exact (carrier (π a)).2.2.2 _ (mem_image_of_mem _ (carrier _).2.1)
      exact fun e _ => miss s ⟨sl,sh⟩ e
    have hgap := constOn _ (isPreconnected_Icc.image _ cg) ag
      (mem_image_of_mem _ (right_mem_Icc.mpr lt.le)) (mem_image_of_mem _ (left_mem_Icc.mpr lt.le))
    rw [high,← low] at hgap
    exact hgap.trans (constOn _ c hf (mem_image_of_mem _ he) (mem_image_of_mem _ hs))
  · let height (z : ℝ × ℝ) := z.1+z.2
    let D := height (q d.snd) - height (q d.fst)
    have hD : D ≠ 0 := by
      intro eq
      apply generic _ _ d.adj.ne
      change (q d.snd).1 + (q d.snd).2 - ((q d.fst).1 + (q d.fst).2) = 0 at eq
      rw [show (q d.fst).1 - (q d.snd).1 = -((q d.fst).2 - (q d.snd).2) by linarith,abs_neg]
    have affineHt (s : ℝ) : height (F d (s,0)) = height (q d.fst) + s*D := by
      rw [center]
      dsimp [height,D]
      ring
    obtain ⟨s,hs,avoid⟩ := (Ioo_infinite (lengths d).2).exists_notMem_finite
      (Set.finite_range (fun v => (height (q v) - height (q d.fst))/D))
    let z := F d (s,0)
    have regular (v : W) : height z ≠ height (q v) := by
      intro eq
      apply avoid
      refine ⟨v, ((eq_div_iff hD).mpr ?_).symm⟩
      change height (F d (s,0)) = _ at eq
      rw [affineHt] at eq
      linarith
    have hit : z ∈ segment ℝ (q d.fst) (q d.snd) := by
      rw [own]
      exact ⟨s,⟨((lengths d).1.trans hs.1).le,by linarith [hs.2,(lengths d).1]⟩,rfl⟩
    obtain ⟨u,hu⟩ := LinearMap.surjective_of_injective ((F d).linear_injective_iff.mpr (inj d))
      ((1,-1) : ℝ × ℝ)
    have shift (h : ℝ) : F d (s+h*u.1,h*u.2) = (z.1+h,z.2-h) := by
      have eq := (F d).map_vadd (s,0) (h • u)
      rw [map_smul,hu] at eq
      change F d (h*u.1+s,h*u.2+0) = (h*1+z.1,h*(-1)+z.2) at eq
      simpa only [add_zero,mul_one,mul_neg,add_comm,sub_eq_neg_add] using eq
    have nz : u.2 ≠ 0 := by
      intro zero
      have eq := shift 1
      rw [zero,mul_zero] at eq
      have heights := congrArg height eq
      rw [affineHt] at heights
      change _ = z.1+1+(z.2-1) at heights
      have atz : z.1+z.2 = height (q d.fst)+s*D := affineHt s
      have hz : u.1 * D = 0 := by linear_combination heights + atz
      obtain hz := (mul_eq_zero.mp hz).resolve_right hD
      rw [hz,mul_zero,add_zero] at eq
      have bad : z.1 = z.1+1 := congrArg Prod.fst eq
      linarith
    have halfConst (x j : ℝ) (hx : x ∈ Icc (t d) (1-t d)) (hj : j ∈ Icc (-w) w)
        (nj : j ≠ 0) : χ (F d (x,j)) = χ (F d (t d, if 0 < j then w else -w)) := by
      have c := (F d).continuous_of_finiteDimensional
      by_cases h : 0 < j
      · rw [if_pos h]
        apply constOn (F d '' (Icc (t d) (1-t d) ×ˢ Ioc 0 w))
          ((isPreconnected_Icc.prod isPreconnected_Ioc).image _ c.continuousOn)
        · rintro _ ⟨⟨k,a⟩,⟨hk,ha⟩,rfl⟩
          exact safe d hk ⟨(neg_nonpos.mpr hw.le).trans ha.1.le,ha.2⟩ (fun _ => ha.1.ne')
        · exact ⟨_,⟨hx,h,hj.2⟩,rfl⟩
        · exact ⟨_,⟨⟨le_rfl,(lengths d).2.le⟩,hw,le_rfl⟩,rfl⟩
      · rw [if_neg h]
        apply constOn (F d '' (Icc (t d) (1-t d) ×ˢ Ico (-w) 0))
          ((isPreconnected_Icc.prod isPreconnected_Ico).image _ c.continuousOn)
        · rintro _ ⟨⟨k,a⟩,⟨hk,ha⟩,rfl⟩
          exact safe d hk ⟨ha.1,ha.2.le.trans hw.le⟩ (fun _ => ha.2.ne)
        · exact ⟨_,⟨hx,hj.1,lt_of_le_of_ne (le_of_not_gt h) nj⟩,rfl⟩
        · exact ⟨_,⟨⟨le_rfl,(lengths d).2.le⟩,le_rfl,neg_lt_zero.mpr hw⟩,rfl⟩
    have near (k : ℝ) : ∀ᶠ h : ℝ in 𝓝 0, s+h*k ∈ Ioo (t d) (1-t d) := by
      apply (show Continuous (fun h : ℝ => s+h*k) by fun_prop).continuousAt.eventually_mem
      simpa using isOpen_Ioo.mem_nhds hs
    have small : ∀ᶠ h : ℝ in 𝓝 0, h*u.2 ∈ Ioo (-w) w := by
      apply (show Continuous (fun h : ℝ => h*u.2) by fun_prop).continuousAt.eventually_mem
      simpa using isOpen_Ioo.mem_nhds (show 0 ∈ Ioo (-w) w from ⟨neg_lt_zero.mpr hw,hw⟩)
    have positive : ∀ᶠ h in 𝓝[>] (0:ℝ), 0 < h := self_mem_nhdsWithin
    obtain ⟨h,hh,large,left,right,sm⟩ := (positive.and ((cross z hit regular).and
        (((near (-u.1)).filter_mono nhdsWithin_le_nhds).and
         (((near u.1).filter_mono nhdsWithin_le_nhds).and
          (small.filter_mono nhdsWithin_le_nhds))))).exists
    have hpos : 0 < h := hh
    have hn := mul_ne_zero hpos.ne' nz
    have hm := halfConst (s+(-h)*u.1) ((-h)*u.2)
      (by simpa [neg_mul,mul_neg] using Ioo_subset_Icc_self left)
      (by rw [neg_mul]; exact ⟨by linarith [sm.2],by linarith [sm.1]⟩)
      (mul_ne_zero (neg_ne_zero.mpr hpos.ne') nz)
    have hp := halfConst (s+h*u.1) (h*u.2) (Ioo_subset_Icc_self right) (Ioo_subset_Icc_self sm) hn
    rw [shift] at hm hp
    simp only [sub_neg_eq_add,← sub_eq_add_neg,neg_mul] at hm
    have diff : χ (F d (t d,w)) ≠ χ (F d (t d,-w)) := by
      intro same
      apply large
      rw [hm,hp]
      split_ifs <;> first | rfl | exact same | exact same.symm
    change χ (F d (t d,-(b d*w))) ≠ χ (F d.symm (t d.symm,-(b d.symm*w)))
    have other := reverse d (1-t d) (b d*w)
    rw [sub_sub_cancel] at other
    rw [equalTime,opposite,neg_mul,neg_neg,other]
    have ht := halfConst (1-t d) (b d*w) ⟨(lengths d).2.le,le_rfl⟩ (tip d).1
      (fun h => (tip d).2.2 (by rw [h,neg_zero]))
    rcases signs d with eq | eq <;> simp only [eq,one_mul,neg_one_mul,neg_neg] at ht ⊢
    · rw [if_pos hw] at ht
      exact ht ▸ diff.symm
    · rw [if_neg (not_lt.mpr (neg_nonpos.mpr hw.le))] at ht
      exact ht ▸ diff
