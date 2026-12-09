import Tablet.StarConfiguration
import Tablet.OffshootMask
import Tablet.StarDemand
import Tablet.PacketMass

-- [TABLET NODE: StarUnitAllocation]
theorem StarUnitAllocation {V : Type*} [Finite V] {G : SimpleGraph V}
    {c : V} {D : Set V} {far : V → V} (hstar : StarConfiguration G c D far)
    {L O : Set V} (hL : L ⊆ insert c D) (hO : O ⊆ L) (exceptional : Prop) :
    ∃ A : Fin 7 → Set V, (∀ j, OffshootMask G L O (A j)) ∧
      ∀ v, StarDemand c L O exceptional v ≤
        PacketMass (fun _ : Fin 7 => (1 : ℚ) / 7) {j | v ∈ A j} := by
-- BODY
  classical
  let w := fun _ : Fin 7 => (1 : ℚ) / 7
  have emptyMass : PacketMass w ∅ = 0 := by simp [PacketMass]
  have fullMass : PacketMass w Set.univ = 1 := by norm_num [PacketMass, w]
  have sliceMass (i : Fin 7) : PacketMass w {i} = 1 / 7 := by simp [PacketMass, w]
  have sixMass : PacketMass w ({0}ᶜ : Set (Fin 7)) = 6 / 7 := by
    norm_num [PacketMass, w, Fin.sum_univ_succ]
  -- A schedule gives masks by keeping just the scheduled vertices of L.
  suffices schedule : ∃ S : V → Set (Fin 7),
      (∀ j, c ∈ L → j ∈ S c → {v | v ∈ O ∧ j ∈ S v}.Subsingleton) ∧
      ∀ v ∈ L, StarDemand c L O exceptional v ≤ PacketMass w (S v) by
    obtain ⟨S, hmarks, hdemand⟩ := schedule
    let A (j : Fin 7) := {v | v ∈ L ∧ j ∈ S v}
    refine ⟨A, ?_, ?_⟩
    · intro j
      have edge {x y : A j} (hxy : (G.induce (A j)).Adj x y) :
          (x : V) = c ∨ (y : V) = c := by
        rcases Set.mem_insert_iff.mp (hL x.property.1) with hc | hd
        · exact Or.inl hc
        obtain ⟨hout, hn⟩ := hstar.2.2.2.1 x hd
        change (y : V) ∈ G.neighborSet x at hxy
        rw [hn] at hxy
        apply Or.inr
        apply (Set.mem_insert_iff.mp hxy).resolve_right
        intro hf
        exact hout (Set.mem_singleton_iff.mp hf ▸ hL y.property.1)
      refine ⟨fun _ hv => hv.1, ?_, ?_⟩
      · intro x p hp
        -- Two distinct cycle neighbors cannot both be the center.
        have notBoth (y : A j) (hy : y ∈ p.support)
            (hall : ∀ z, p.toSubgraph.Adj y z → (z : V) = c) : False := by
          have hs : (p.toSubgraph.neighborSet y).Subsingleton := by
            intro a ha b hb
            exact Subtype.ext ((hall a ha).trans (hall b hb).symm)
          have hle := Set.ncard_le_one_iff_subsingleton.mpr hs
          rw [hp.ncard_neighborSet_toSubgraph_eq_two hy] at hle
          exact (by decide : ¬ 2 ≤ 1) hle
        have center (y : A j) (hy : y ∈ p.support) : (y : V) = c := by
          by_contra h
          exact notBoth y hy fun _ hz => (edge hz.adj_sub).resolve_left h
        exact notBoth x p.start_mem_support fun z hz =>
          center z (SimpleGraph.Walk.mem_support_of_adj_toSubgraph hz.symm)
      · intro x y hx hy hne
        by_cases hc : c ∈ A j
        · exact False.elim (hne (Subtype.ext (hmarks j hc.1 hc.2
              ⟨hx, x.property.2⟩ ⟨hy, y.property.2⟩)))
        · have hbot : G.induce (A j) = ⊥ := by
            apply SimpleGraph.eq_bot_iff_forall_not_adj.mpr
            intro u v huv
            rcases edge huv with hu | hv
            · exact hc (hu ▸ u.property)
            · exact hc (hv ▸ v.property)
          rwa [hbot, SimpleGraph.reachable_bot]
    · intro v
      by_cases hv : v ∈ L
      · have heq : {j | v ∈ A j} = S v := by ext j; simp [A, hv]
        rw [heq]
        exact hdemand v hv
      · have heq : {j | v ∈ A j} = ∅ := by ext j; simp [A, hv]
        change StarDemand c L O exceptional v ≤ PacketMass w _
        rw [heq, emptyMass]
        simp [StarDemand, hv]
  by_cases hcL : c ∈ L
  swap
  · refine ⟨fun _ => Set.univ, fun _ hc => (hcL hc).elim, ?_⟩
    intro v hv
    have hvc : v ≠ c := fun h => hcL (h ▸ hv)
    have hcO : c ∉ O := fun h => hcL (hO h)
    by_cases hm : v ∈ O <;> norm_num [StarDemand, hv, hm, hvc, hcO, fullMass]
  by_cases hcO : c ∈ O
  swap
  · have leaf (v : V) (h : v ∈ O) : v ∈ D :=
      (Set.mem_insert_iff.mp (hL (hO h))).resolve_left fun he => hcO (he ▸ h)
    let _ := Fintype.ofFinite D
    have hcard : Fintype.card D ≤ 7 := by
      rw [Set.fintypeCard_eq_ncard D]
      exact hstar.2.2.1
    let e : D ↪ Fin 7 := (Fintype.equivFin D).toEmbedding.trans (Fin.castLEEmb hcard)
    let S (v : V) : Set (Fin 7) := if h : v ∈ O then {e ⟨v, leaf v h⟩} else Set.univ
    refine ⟨S, ?_, ?_⟩
    · intro j _ _ x hx y hy
      obtain ⟨hxO, hxj⟩ := hx
      obtain ⟨hyO, hyj⟩ := hy
      have hx' : j = e ⟨x, leaf x hxO⟩ := by simpa [S, hxO] using hxj
      have hy' : j = e ⟨y, leaf y hyO⟩ := by simpa [S, hyO] using hyj
      exact congrArg Subtype.val (e.injective (hx'.symm.trans hy'))
    · intro v hv
      by_cases hm : v ∈ O
      · have hvc : v ≠ c := fun he => hcO (he ▸ hm)
        simp [StarDemand, hv, hm, hvc, hcO, S, sliceMass]
      · simp [StarDemand, hv, hm, S, fullMass]
  by_cases hex : exceptional
  · let S (v : V) : Set (Fin 7) := if v = c ∨ v ∉ O then Set.univ else ∅
    refine ⟨S, ?_, ?_⟩
    · intro j _ _ x hx y hy
      have onlyCenter (v : V) (hm : v ∈ O) (hj : j ∈ S v) : v = c := by
        by_contra h
        simp [S, hm, h] at hj
      exact (onlyCenter x hx.1 hx.2).trans (onlyCenter y hy.1 hy.2).symm
    · intro v hv
      by_cases hc : v = c <;> by_cases hm : v ∈ O <;>
        simp [StarDemand, hv, hm, hc, hcO, hex, S, fullMass, emptyMass, hcL]
  · let S (v : V) : Set (Fin 7) :=
      if v = c then {0}ᶜ else if v ∈ O then {0} else Set.univ
    refine ⟨S, ?_, ?_⟩
    · intro j _ hcj x hx y hy
      have hj : j ≠ 0 := by simpa [S] using hcj
      have onlyCenter (v : V) (hm : v ∈ O) (hjv : j ∈ S v) : v = c := by
        by_contra h
        exact hj (by simpa [S, h, hm] using hjv)
      exact (onlyCenter x hx.1 hx.2).trans (onlyCenter y hy.1 hy.2).symm
    · intro v hv
      by_cases hc : v = c <;> by_cases hm : v ∈ O <;>
        simp [StarDemand, hv, hm, hc, hcO, hex, S, fullMass, sixMass, sliceMass, hcL]
