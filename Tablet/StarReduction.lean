import Tablet.StarLists
import Tablet.StarUnitAllocation
import Tablet.StarCoverage
import Tablet.OffshootAllocate
import Tablet.PacketCritical
import Tablet.PacketRestriction
import Tablet.EffectiveDegree

-- [TABLET NODE: StarReduction]
theorem StarReduction {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {ε : ℚ} (he : ε ≤ 5 / 49) (hg : 5 ≤ G.egirth) (hd : ∀ v, 2 ≤ G.degree v)
    (hcrit : PacketCritical G (2 - ε)) (c : V)
    (heff : EffectiveDegree G c ≤ 2) (hn : ∃ u, G.Adj c u ∧ G.degree u = 2) :
    10 ≤ G.degree c := by
-- BODY
  classical
  by_contra hsmall
  let N := G.neighborFinset c
  let B := N.filter fun u => G.degree u = 2
  have hN : N.card = G.degree c := rfl
  have hpart : B.card + EffectiveDegree G c = N.card := by
    have heq : (N.filter fun u => ¬ G.degree u = 2) =
        N.filter fun u => 3 ≤ G.degree u := by
      apply Finset.filter_congr
      intro u _
      have := hd u
      omega
    have hp := N.card_filter_add_card_filter_not (fun u => G.degree u = 2)
    rwa [heq] at hp
  obtain ⟨u₀, hcu₀, hu₀⟩ := hn
  have hBpos : 0 < B.card := Finset.card_pos.mpr
    ⟨u₀, Finset.mem_filter.mpr ⟨(G.mem_neighborFinset c u₀).mpr hcu₀, hu₀⟩⟩
  obtain ⟨D, hDB, hr⟩ := Finset.exists_subset_card_eq
    (show max 1 (N.card - 2) ≤ B.card by omega)
  have hDN : D ⊆ N := hDB.trans (Finset.filter_subset ..)
  have hadj {u : V} (hu : u ∈ D) : G.Adj c u := (G.mem_neighborFinset c u).mp (hDN hu)
  have hc : c ∉ D := fun h => (hadj h).ne rfl
  -- The second neighbor of a leaf cannot itself be a selected leaf.
  have hfar (u : V) : ∃ v : V, u ∈ D →
      v ∉ insert c (D : Set V) ∧ G.neighborSet u = {c, v} := by
    by_cases hu : u ∈ D
    · have hdeg : (G.neighborFinset u).card = 2 := (Finset.mem_filter.mp (hDB hu)).2
      obtain ⟨a, b, hab, hpair⟩ := Finset.card_eq_two.mp hdeg
      have hcu := hadj hu
      have hcPair : c ∈ G.neighborFinset u := (G.mem_neighborFinset u c).mpr hcu.symm
      rw [hpair, Finset.mem_insert, Finset.mem_singleton] at hcPair
      have hother : ∃ v : V, v ≠ c ∧ G.neighborFinset u = {c, v} := by
        rcases hcPair with rfl | rfl
        · exact ⟨b, hab.symm, hpair⟩
        · exact ⟨a, hab, hpair.trans (Finset.pair_comm ..)⟩
      obtain ⟨v, hvc, hv⟩ := hother
      have huv : G.Adj u v := (G.mem_neighborFinset u v).mp (by simp [hv])
      refine ⟨v, fun _ => ⟨?_, ?_⟩⟩
      · rintro (heq | hmem)
        · exact hvc heq
        have hcv := hadj hmem
        let w : G.Walk c c := .cons hcu (.cons huv (.cons hcv.symm .nil))
        have hcycle : w.IsCycle := by
          apply SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mpr
          constructor
          · change (SimpleGraph.Walk.cons huv (.cons hcv.symm .nil)).IsPath
            simp [SimpleGraph.Walk.isPath_def, huv.ne, hcu.ne.symm, hvc]
          · exact le_refl 3
        have h53 : (5 : ℕ∞) ≤ 3 := hg.trans (SimpleGraph.egirth_le_length hcycle)
        exact (by decide : ¬ (5 : ℕ∞) ≤ 3) h53
      · rw [← G.coe_neighborFinset, hv]
        simp
    · exact ⟨c, fun h => (hu h).elim⟩
  choose far hfar using hfar
  have hstar : StarConfiguration G c (D : Set V) far := by
    refine ⟨hc, ?_, ?_, hfar, ?_⟩
    · rw [Set.ncard_coe_finset, hr]
      exact le_max_left ..
    · rw [Set.ncard_coe_finset, hr]
      omega
    · rw [← G.coe_neighborFinset, ← Finset.coe_sdiff, Set.ncard_coe_finset]
      rw [Finset.card_sdiff_of_subset hDN, hr]
      omega
  have hproper : (D : Set V)ᶜ ≠ Set.univ := by
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (show 0 < D.card by omega)
    intro h
    have hout : u ∈ (D : Set V)ᶜ := h ▸ Set.mem_univ u
    exact hout hu
  obtain ⟨p⟩ := hcrit.2 _ hproper
  let S := insert c (D : Set V)
  let W (i : Fin p.n) := p.active i \ {c}
  have hsub : Sᶜ ⊆ (D : Set V)ᶜ :=
    fun _ hv hD => hv (Set.mem_insert_of_mem c hD)
  have hW (i : Fin p.n) : W i = p.active i ∩ Sᶜ := by
    ext v
    change (v ∈ p.active i ∧ v ∉ ({c} : Set V)) ↔ v ∈ p.active i ∧ v ∉ S
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨fun h => ⟨h.1, h.2, p.inside i h.1⟩, fun h => ⟨h.1, h.2.1⟩⟩
  have hold := (PacketRestriction p hsub).2
  obtain ⟨L, O, hsets, hleaf, hcenter, hglue⟩ := StarLists hstar p
  let exceptional := 1 - 7 * ε / 5 < PacketMass p.weight {j | c ∉ L j}
  let d (i : Fin p.n) := StarDemand c (L i) (O i) exceptional
  apply hcrit.1
  apply OffshootAllocate S p.weight W L O d p.nonneg p.total
  · intro i
    rw [hW]
    exact Set.inter_subset_right
  · exact fun i => (hsets i).1
  · exact fun i => (hsets i).2.1
  · intro i v
    dsimp only [d, StarDemand]
    repeat' split <;> norm_num
  · intro v hv
    simpa only [hW] using hold v hv
  · intro i
    refine ⟨7, by decide, ?_⟩
    exact StarUnitAllocation hstar (hsets i).1 (hsets i).2.1 exceptional
  · exact StarCoverage hc he p.weight p.nonneg p.total L O
      (fun i => (hsets i).2.1) (fun i => (hsets i).2.2) hleaf hcenter.1 hcenter.2
  · exact hglue
