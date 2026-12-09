import Tablet.LightPathConfiguration
import Tablet.OffshootMask
import Tablet.PacketMass
import Tablet.PathDemand

-- [TABLET NODE: PathUnitAllocation]
theorem PathUnitAllocation {V : Type*} [Finite V] {G : SimpleGraph V}
    {c a b z : V} {x y far : V → V} {arms : V → Set V}
    (hpath : LightPathConfiguration G c a b z x y far arms)
    {L O : Set V} (hL : L ⊆ ({c, a, b} : Set V)) (hO : O ⊆ L) (exceptional : Prop) :
    ∃ A : Fin 5 → Set V, (∀ j, OffshootMask G L O (A j)) ∧
      ∀ v, PathDemand c L O exceptional v ≤
        PacketMass (fun _ : Fin 5 => (1 : ℚ) / 5) {j | v ∈ A j} := by
-- BODY
  classical
  let w := fun _ : Fin 5 => (1 : ℚ) / 5
  have emptyMass : PacketMass w ∅ = 0 := by simp [PacketMass]
  have fullMass : PacketMass w Set.univ = 1 := by norm_num [PacketMass, w]
  have demand_le_one (v : V) : PathDemand c L O exceptional v ≤ 1 := by
    unfold PathDemand
    split_ifs <;> norm_num
  -- Every local edge meets the center: the other neighbors of an end
  -- are its two exterior neighbors and its exterior arms.
  have edge {u v : V} (hu : u ∈ L) (hv : v ∈ L) (huv : G.Adj u v) :
      u = c ∨ v = c := by
    rcases Set.mem_insert_iff.mp (hL hu) with hc | he
    · exact Or.inl hc
    obtain ⟨_, hx, hy, _, _, _, hn, harm⟩ := hpath.2.2.2.2 u he
    change v ∈ G.neighborSet u at huv
    rw [hn] at huv
    rcases Set.mem_insert_iff.mp huv with hc | hs
    · exact Or.inr hc
    rcases Set.mem_insert_iff.mp hs with rfl | hs
    · exact (hx (hL hv)).elim
    rcases Set.mem_insert_iff.mp hs with rfl | ha
    · exact (hy (hL hv)).elim
    · exact ((harm v ha).1 (hL hv)).elim
  suffices schedule : ∃ S : V → Set (Fin 5),
      (∀ j, c ∈ L → j ∈ S c → {v | v ∈ O ∧ j ∈ S v}.Subsingleton) ∧
      ∀ v ∈ L, PathDemand c L O exceptional v ≤ PacketMass w (S v) by
    obtain ⟨S, hmarks, hdemand⟩ := schedule
    let A (j : Fin 5) := {v | v ∈ L ∧ j ∈ S v}
    refine ⟨A, ?_, ?_⟩
    · intro j
      have incident {u v : A j} (h : (G.induce (A j)).Adj u v) :
          (u : V) = c ∨ (v : V) = c := edge u.property.1 v.property.1 h
      refine ⟨fun _ hv => hv.1, ?_, ?_⟩
      · intro u p hp
        -- A cycle vertex needs two distinct neighbors on the cycle.
        have notBoth (v : A j) (hv : v ∈ p.support)
            (hall : ∀ t, p.toSubgraph.Adj v t → (t : V) = c) : False := by
          have hs : (p.toSubgraph.neighborSet v).Subsingleton := by
            intro s hs t ht
            exact Subtype.ext ((hall s hs).trans (hall t ht).symm)
          have hle := Set.ncard_le_one_iff_subsingleton.mpr hs
          rw [hp.ncard_neighborSet_toSubgraph_eq_two hv] at hle
          exact (by decide : ¬ 2 ≤ 1) hle
        have center (v : A j) (hv : v ∈ p.support) : (v : V) = c := by
          by_contra h
          exact notBoth v hv fun _ ht => (incident ht.adj_sub).resolve_left h
        exact notBoth u p.start_mem_support fun t ht =>
          center t (SimpleGraph.Walk.mem_support_of_adj_toSubgraph ht.symm)
      · intro u v hu hv hne
        by_cases hc : c ∈ A j
        · exact False.elim (hne (Subtype.ext (hmarks j hc.1 hc.2
              ⟨hu, u.property.2⟩ ⟨hv, v.property.2⟩)))
        · have hbot : G.induce (A j) = ⊥ := by
            apply SimpleGraph.eq_bot_iff_forall_not_adj.mpr
            intro s t hst
            rcases incident hst with hs | ht
            · exact hc (hs ▸ s.property)
            · exact hc (ht ▸ t.property)
          rwa [hbot, SimpleGraph.reachable_bot]
    · intro v
      by_cases hv : v ∈ L
      · have heq : {j | v ∈ A j} = S v := by ext j; simp [A, hv]
        rw [heq]
        exact hdemand v hv
      · have heq : {j | v ∈ A j} = ∅ := by ext j; simp [A, hv]
        change PathDemand c L O exceptional v ≤ PacketMass w _
        rw [heq, emptyMass]
        simp [PathDemand, hv]
  by_cases homit : exceptional ∨ c ∉ L
  · let S (v : V) : Set (Fin 5) := if v = c then ∅ else Set.univ
    refine ⟨S, ?_, ?_⟩
    · intro j _ hj
      simp [S] at hj
    · intro v hv
      by_cases he : v = c
      · subst v
        have hex : exceptional := homit.resolve_right (not_not_intro hv)
        simp [S, PathDemand, hv, hex, emptyMass]
      · simpa [S, he, fullMass] using demand_le_one v
  have hex : ¬ exceptional := fun h => homit (Or.inl h)
  by_cases honly : O ⊆ {c}
  · refine ⟨fun _ => Set.univ, ?_, ?_⟩
    · intro j _ _ u hu v hv
      exact (Set.mem_singleton_iff.mp (honly hu.1)).trans
        (Set.mem_singleton_iff.mp (honly hv.1)).symm
    · intro v _
      rw [fullMass]
      exact demand_le_one v
  let firstThree : Set (Fin 5) := {j | j.val < 3}
  have firstMass : PacketMass w firstThree = 3 / 5 := by
    norm_num [PacketMass, w, firstThree, Fin.sum_univ_succ, Fin.val_succ]
  by_cases hcO : c ∈ O
  · let lastTwo : Set (Fin 5) := {j | 3 ≤ j.val}
    have twoMass : PacketMass w lastTwo = 2 / 5 := by
      norm_num [PacketMass, w, lastTwo, Fin.sum_univ_succ, Fin.val_succ]
    let S (v : V) : Set (Fin 5) :=
      if v = c then lastTwo else if v ∈ O then firstThree else Set.univ
    refine ⟨S, ?_, ?_⟩
    · intro j _ hj u hu v hv
      have hjc : 3 ≤ j.val := by simpa [S, lastTwo] using hj
      have onlyCenter (t : V) (ht : t ∈ O) (hjt : j ∈ S t) : t = c := by
        by_contra h
        have hj' : j.val < 3 := by simpa [S, h, ht, firstThree] using hjt
        exact (Nat.not_lt_of_ge hjc) hj'
      exact (onlyCenter u hu.1 hu.2).trans (onlyCenter v hv.1 hv.2).symm
    · intro v hv
      by_cases he : v = c
      · subst v
        simp [S, PathDemand, hv, hcO, hex, twoMass]
      · by_cases hm : v ∈ O <;> simp [S, PathDemand, hv, he, hm, hex, firstMass, fullMass]
  · let outer : Set (Fin 5) := {j | j.val ≠ 2}
    let lastThree : Set (Fin 5) := {j | 2 ≤ j.val}
    have outerMass : PacketMass w outer = 4 / 5 := by
      norm_num [PacketMass, w, outer, Fin.sum_univ_succ, Fin.val_succ]
    have lastMass : PacketMass w lastThree = 3 / 5 := by
      norm_num [PacketMass, w, lastThree, Fin.sum_univ_succ, Fin.val_succ]
    let S (v : V) : Set (Fin 5) :=
      if v = c then outer else if v ∉ O then Set.univ
      else if v = a then firstThree else lastThree
    refine ⟨S, ?_, ?_⟩
    · intro j _ hj u hu v hv
      have hjc : j.val ≠ 2 := by simpa [S, outer] using hj
      -- Away from the middle slice, active marks must all be the same end.
      have onlyEnd (t : V) (ht : t ∈ O) (hjt : j ∈ S t) :
          t = (if j.val < 2 then a else b) := by
        have htc : t ≠ c := fun he => hcO (he ▸ ht)
        rcases (Set.mem_insert_iff.mp (hL (hO ht))).resolve_left htc with ha | hb
        · subst t
          have hja : j.val < 3 := by simpa [S, htc, ht, firstThree] using hjt
          rw [if_pos (show j.val < 2 by omega)]
        · have htb : t = b := Set.mem_singleton_iff.mp hb
          have hta : t ≠ a := fun he => hpath.1 (he.symm.trans htb)
          have hjb : 2 ≤ j.val := by simpa [S, htc, ht, hta, lastThree] using hjt
          rw [if_neg (Nat.not_lt_of_ge hjb)]
          exact htb
      exact (onlyEnd u hu.1 hu.2).trans (onlyEnd v hv.1 hv.2).symm
    · intro v hv
      by_cases he : v = c
      · subst v
        simp [S, PathDemand, hv, hcO, hex, outerMass]
      · by_cases hm : v ∈ O
        · rcases eq_or_ne v a with rfl | ha
          · simp [S, PathDemand, hv, he, hm, hex, firstMass]
          · simp [S, PathDemand, hv, he, hm, ha, hex, lastMass]
        · simp [S, PathDemand, hv, he, hm, fullMass]
