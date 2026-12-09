import Tablet.StarReduction
import Tablet.LightVertex
import Tablet.ArmNormalization
import Tablet.PathJointLists
import Tablet.PathUnitAllocation
import Tablet.PathCoverage
import Tablet.PacketRestriction

-- [TABLET NODE: PathReduction]
theorem PathReduction {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {ε : ℚ} (he₀ : 0 ≤ ε) (he : ε ≤ 1 / 324) (hg : 5 ≤ G.egirth)
    (hd : ∀ v, 2 ≤ G.degree v) (hcrit : PacketCritical G (2 - ε))
    (c : V) (hc : G.degree c = 3) :
    ¬ ∃ a b, G.Adj c a ∧ G.Adj c b ∧ a ≠ b ∧ LightVertex G a ∧ LightVertex G b := by
-- BODY
  classical
  rintro ⟨a, b, hca, hcb, hab, ha, hb⟩
  let ends : Set V := {a, b}
  let S := insert c ends
  have hae : a ∈ ends := Set.mem_insert ..
  have hbe : b ∈ ends := Set.mem_insert_of_mem _ rfl
  have hend {e : V} (h : e ∈ ends) : G.Adj c e ∧ LightVertex G e := by
    rcases (show e = a ∨ e = b from h) with rfl | rfl
    · exact ⟨hca, ha⟩
    · exact ⟨hcb, hb⟩
  have hcOut : c ∉ ends := fun h => (hend h).1.ne rfl
  have hconfig : ∃ z x y far arms, LightPathConfiguration G c a b z x y far arms := by
    as_aux_lemma =>
      let B (v : V) := (G.neighborFinset v).filter fun u => G.degree u = 2
      let E (v : V) := (G.neighborFinset v).filter fun u => 3 ≤ G.degree u
      have memB (v u : V) : u ∈ B v ↔ G.Adj v u ∧ G.degree u = 2 := by
        simp [B]
      have memE (v u : V) : u ∈ E v ↔ G.Adj v u ∧ 3 ≤ G.degree u := by
        simp [E]
      have part (v : V) : (B v).card + EffectiveDegree G v = G.degree v := by
        have hp := (G.neighborFinset v).card_filter_add_card_filter_not
          (fun u => G.degree u = 2)
        have heq : ((G.neighborFinset v).filter fun u => ¬ G.degree u = 2) = E v := by
          apply Finset.filter_congr
          intro u _
          have := hd u
          omega
        rwa [heq] at hp
      have star (v : V) (hv : EffectiveDegree G v ≤ 2) (u : V) (hu : u ∈ B v) :
          10 ≤ G.degree v :=
        StarReduction (by linarith : ε ≤ 5 / 49) hg hd hcrit v hv ⟨u, (memB v u).mp hu⟩
      have no22 {u v : V} (hu : G.degree u = 2) (huv : G.Adj u v) : G.degree v ≠ 2 := by
        intro hv
        have hp := part u
        have := star u (by omega) v ((memB u v).mpr ⟨huv, hv⟩)
        omega
      have centerNbr {v : V} (hcv : G.Adj c v) : 3 ≤ G.degree v := by
        by_contra hn
        have hv := hd v
        have hmem := (memB c v).mpr ⟨hcv, by omega⟩
        have hpos := Finset.card_pos.mpr ⟨v, hmem⟩
        have hp := part c
        have := star c (by omega) v hmem
        omega
      have endCounts (e : V) (he' : e ∈ ends) :
          (E e).card = 3 ∧ (B e).card ≤ 2 := by
        obtain ⟨hce, hel⟩ := hend he'
        obtain ⟨heff, hsmall⟩ := hel
        have hdeg := centerNbr hce
        have hp := part e
        change (E e).card ≤ 3 at heff
        change (B e).card + (E e).card = _ at hp
        by_contra hn
        have hle : (E e).card ≤ 2 := by omega
        obtain ⟨u, hu⟩ := Finset.card_pos.mp (show 0 < (B e).card by omega)
        have := star e hle u hu
        omega
      -- Girth excludes an edge between the ends and any second common neighbor.
      have noAB : ¬ G.Adj a b := by
        intro h
        let w : G.Walk c c := .cons hca (.cons h (.cons hcb.symm .nil))
        have hw : w.IsCycle := by
          apply SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mpr
          constructor
          · change (SimpleGraph.Walk.cons h (.cons hcb.symm .nil)).IsPath
            simp [SimpleGraph.Walk.isPath_def, hab, hca.ne.symm, hcb.ne.symm]
          · exact le_refl 3
        exact (by decide : ¬ (5 : ℕ∞) ≤ 3) (hg.trans (SimpleGraph.egirth_le_length hw))
      have noEnds {e f : V} (he' : e ∈ ends) (hf : f ∈ ends) : ¬ G.Adj e f := by
        have hef : e = a ∨ e = b := he'
        have hff : f = a ∨ f = b := hf
        rcases hef with rfl | rfl <;> rcases hff with rfl | rfl
        · exact G.loopless.irrefl _
        · exact noAB
        · exact fun h => noAB h.symm
        · exact G.loopless.irrefl _
      have exterior {e v : V} (he' : e ∈ ends) (hev : G.Adj e v) (hvc : v ≠ c) :
          v ∉ S := fun h => (Set.mem_insert_iff.mp h).elim hvc (fun hv => noEnds he' hv hev)
      have owner {e f u : V} (he' : e ∈ ends) (hf : f ∈ ends) (heu : G.Adj e u)
          (hfu : G.Adj f u) (huc : u ≠ c) : e = f := by
        by_contra hef
        have hce := (hend he').1
        have hcf := (hend hf).1
        let w : G.Walk c c := .cons hce (.cons heu (.cons hfu.symm (.cons hcf.symm .nil)))
        have hw : w.IsCycle := by
          apply SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mpr
          constructor
          · change (SimpleGraph.Walk.cons heu (.cons hfu.symm (.cons hcf.symm .nil))).IsPath
            simp [SimpleGraph.Walk.isPath_def, heu.ne, hef, hce.ne.symm, hfu.ne.symm,
              huc, hcf.ne.symm]
          · exact (by decide : 3 ≤ 4)
        exact (by decide : ¬ (5 : ℕ∞) ≤ 4) (hg.trans (SimpleGraph.egirth_le_length hw))
      let N := G.neighborFinset c
      have hNa : a ∈ N := (G.mem_neighborFinset ..).mpr hca
      have hNb : b ∈ N.erase a := Finset.mem_erase.mpr ⟨hab.symm, (G.mem_neighborFinset ..).mpr hcb⟩
      have hNcard : N.card = 3 := hc
      obtain ⟨z, hz⟩ := Finset.card_eq_one.mp (show ((N.erase a).erase b).card = 1 by
        rw [Finset.card_erase_of_mem hNb, Finset.card_erase_of_mem hNa, hNcard])
      have hzm : z ∈ (N.erase a).erase b := hz ▸ Finset.mem_singleton_self _
      obtain ⟨hzb, hzm'⟩ := Finset.mem_erase.mp hzm
      obtain ⟨hza, hzN⟩ := Finset.mem_erase.mp hzm'
      have hcz := (G.mem_neighborFinset c z).mp hzN
      have hN : N = {a, b, z} := by
        calc N = insert a (N.erase a) := (Finset.insert_erase hNa).symm
             _ = insert a (insert b ((N.erase a).erase b)) := by rw [Finset.insert_erase hNb]
             _ = _ := by rw [hz]
      -- At each end remove the center from its three effective neighbors.
      have ordinary (e : V) : ∃ x y : V, e ∈ ends → x ≠ y ∧
          x ∈ (E e).erase c ∧ y ∈ (E e).erase c ∧ E e = {c, x, y} := by
        by_cases he' : e ∈ ends
        · have hmem := (memE e c).mpr ⟨(hend he').1.symm, by omega⟩
          obtain ⟨x, y, hxy, hpair⟩ := Finset.card_eq_two.mp
            (show ((E e).erase c).card = 2 by
              rw [Finset.card_erase_of_mem hmem, (endCounts e he').1])
          refine ⟨x, y, fun _ => ⟨hxy, by simp [hpair], by simp [hpair], ?_⟩⟩
          exact (Finset.insert_erase hmem).symm.trans (congrArg (insert c) hpair)
        · exact ⟨a, b, fun h => (he' h).elim⟩
      choose x y hxy using ordinary
      let arms (e : V) : Set V := B e
      let U := arms a ∪ arms b
      have armDegree {u : V} (hu : u ∈ U) : G.degree u = 2 :=
        hu.elim (fun h => ((memB a u).mp h).2) (fun h => ((memB b u).mp h).2)
      have armFar (u : V) : ∃ f : V, ∀ e ∈ ends, u ∈ B e →
          f ∉ S ∧ f ∉ U ∧ G.neighborSet u = {e, f} := by
        by_cases h : ∃ e ∈ ends, u ∈ B e
        · obtain ⟨e, he', hue⟩ := h
          obtain ⟨heu, hdeg⟩ := (memB e u).mp hue
          have huc : u ≠ c := by rintro rfl; omega
          have hem := (G.mem_neighborFinset u e).mpr heu.symm
          obtain ⟨f, hpair⟩ := Finset.card_eq_one.mp
            (show ((G.neighborFinset u).erase e).card = 1 by
              rw [Finset.card_erase_of_mem hem, G.card_neighborFinset_eq_degree, hdeg])
          have hfm : f ∈ (G.neighborFinset u).erase e := hpair ▸ Finset.mem_singleton_self _
          obtain ⟨hfe, hfu⟩ := Finset.mem_erase.mp hfm
          have huf := (G.mem_neighborFinset u f).mp hfu
          have hfc : f ≠ c := by
            rintro rfl
            have := centerNbr huf.symm
            omega
          refine ⟨f, fun e' he'' hue' => ?_⟩
          have heq := owner he'' he' ((memB e' u).mp hue').1 heu huc
          subst e'
          refine ⟨fun hS => (Set.mem_insert_iff.mp hS).elim hfc
            (fun hf => hfe (owner hf he' huf.symm heu huc)),
            fun hU => no22 hdeg huf (armDegree hU), ?_⟩
          have hp := (Finset.insert_erase hem).symm.trans (congrArg (insert e) hpair)
          rw [← G.coe_neighborFinset, hp]
          simp
        · exact ⟨c, fun e he' hu => (h ⟨e, he', hu⟩).elim⟩
      choose far hfar using armFar
      refine ⟨z, x, y, far, arms, hab, hcOut, ?_, ?_, ?_⟩
      · simp [hcz.ne.symm, hza, hzb]
      · rw [← G.coe_neighborFinset]
        change (N : Set V) = _
        rw [hN]
        simp
      intro e he'
      obtain ⟨hne, hxm, hym, hE⟩ := hxy e he'
      obtain ⟨hxc, hx⟩ := Finset.mem_erase.mp hxm
      obtain ⟨hyc, hy⟩ := Finset.mem_erase.mp hym
      obtain ⟨hex, hdx⟩ := (memE ..).mp hx
      obtain ⟨hey, hdy⟩ := (memE ..).mp hy
      refine ⟨hne, exterior he' hex hxc, exterior he' hey hyc, ?_, ?_, ?_, ?_, ?_⟩
      · intro h
        have := armDegree h
        omega
      · intro h
        have := armDegree h
        omega
      · simpa only [arms, Set.ncard_coe_finset] using (endCounts e he').2
      · ext v
        have hmem := memE e v
        rw [hE] at hmem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        change G.Adj e v ↔ v = c ∨ v = x e ∨ v = y e ∨ v ∈ B e
        rw [memB]
        have hv := hd v
        constructor
        · intro hev
          by_cases hv2 : G.degree v = 2
          · exact Or.inr (Or.inr (Or.inr ⟨hev, hv2⟩))
          · rcases hmem.mpr ⟨hev, by omega⟩ with h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
        · rintro (rfl | rfl | rfl | h)
          · exact (hend he').1.symm
          · exact hex
          · exact hey
          · exact h.1
      · intro u hu
        obtain ⟨heu, hdeg⟩ := (memB e u).mp hu
        have huc : u ≠ c := by rintro rfl; omega
        exact ⟨exterior he' heu huc, hfar u e he' hu⟩
  obtain ⟨z, x, y, far, arms, hpath⟩ := hconfig
  let U := arms a ∪ arms b
  have armOwner {u : V} (hu : u ∈ U) : ∃ e ∈ ends, u ∈ arms e :=
    hu.elim (fun h => ⟨a, hae, h⟩) (fun h => ⟨b, hbe, h⟩)
  have outside {v : V} (hv : v ∉ S) : v ∈ ({c} : Set V)ᶜ :=
    fun h => hv (Set.mem_insert_iff.mpr (Or.inl h))
  have hU : U ⊆ ({c} : Set V)ᶜ := by
    intro u hu
    obtain ⟨e, he', hue⟩ := armOwner hu
    exact outside ((hpath.2.2.2.2 e he').2.2.2.2.2.2.2 u hue).1
  have hfar (u : V) (hu : u ∈ U) : far u ∈ ({c} : Set V)ᶜ \ U ∧
      ∃ e : V, e ≠ far u ∧ G.neighborSet u = {e, far u} := by
    obtain ⟨e, he', hue⟩ := armOwner hu
    obtain ⟨_, hout, hnot, hpair⟩ := (hpath.2.2.2.2 e he').2.2.2.2.2.2.2 u hue
    refine ⟨⟨outside hout, hnot⟩, e, ?_, hpair⟩
    rintro heq
    exact hout (Set.mem_insert_of_mem c (heq ▸ he'))
  obtain ⟨p⟩ := hcrit.2 ({c} : Set V)ᶜ (by simp)
  obtain ⟨q, hover⟩ := ArmNormalization he₀ hU far hfar p
  let W (i : Fin q.n) := q.active i \ ends
  have hW (i : Fin q.n) : W i = q.active i ∩ Sᶜ := by
    ext v
    change (v ∈ q.active i ∧ v ∉ ends) ↔ v ∈ q.active i ∧ v ∉ insert c ends
    simp only [Set.mem_insert_iff, not_or]
    exact ⟨fun h => ⟨h.1, q.inside i h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
  have hold := (PacketRestriction q (show Sᶜ ⊆ ({c} : Set V)ᶜ from fun _ => outside)).2
  obtain ⟨L, O, hsets, hcenter, hends, hglue⟩ := PathJointLists hpath he₀ q hover
  let exceptional (i : Fin q.n) :=
    ∃ e ∈ ends, e ∈ O i ∧ 1 - 17 * ε < PacketMass q.weight {j | e ∉ L j}
  let d (i : Fin q.n) := PathDemand c (L i) (O i) (exceptional i)
  apply hcrit.1
  apply OffshootAllocate S q.weight W L O d q.nonneg q.total
  · intro i
    rw [hW]
    exact Set.inter_subset_right
  · exact fun i => (hsets i).2.1
  · exact fun i => (hsets i).2.2
  · intro i v
    dsimp only [d, PathDemand]
    repeat' split <;> norm_num
  · intro v hv
    simpa only [hW] using hold v hv
  · intro i
    exact ⟨5, by decide, PathUnitAllocation hpath (hsets i).2.1 (hsets i).2.2 (exceptional i)⟩
  · exact PathCoverage hcOut he₀ he q.weight q.nonneg q.total L O
      (fun i => (hsets i).1) (fun i => (hsets i).2.2) hcenter hends
  · exact hglue
