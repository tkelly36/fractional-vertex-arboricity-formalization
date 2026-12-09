import Tablet.ForestPackets

-- [TABLET NODE: ArmNormalization]
theorem ArmNormalization {V : Type*} [Finite V] {G : SimpleGraph V}
    {S U : Set V} {ε : ℚ} (he : 0 ≤ ε) (hU : U ⊆ S) (far : V → V)
    (hfar : ∀ u ∈ U, far u ∈ S \ U ∧ ∃ e : V, e ≠ far u ∧
      G.neighborSet u = {e, far u})
    (p : ForestPackets G (2 - ε) S) :
    ∃ q : ForestPackets G (2 - ε) S, ∀ u ∈ U,
      PacketMass q.weight {i | u ∈ q.active i ∧ far u ∈ q.active i} = ε := by
-- BODY
  classical
  let _ := Fintype.ofFinite V
  have normalize (T : Finset V) (hT : ∀ a ∈ T, a ∈ U) :
      ∃ q : ForestPackets G (2 - ε) S, ∀ a ∈ T,
        PacketMass q.weight {i | a ∈ q.active i ∧ far a ∈ q.active i} = ε := by
    induction T using Finset.induction_on with
    | empty => exact ⟨p, by simp⟩
    | @insert u T huT ih =>
      have hu := hT u (Finset.mem_insert_self u T)
      have hOld (a) (ha : a ∈ T) := hT a (Finset.mem_insert_of_mem ha)
      obtain ⟨r, hr⟩ := ih hOld
      obtain ⟨hf, e, _, hNbr⟩ := hfar u hu
      have hfu : far u ≠ u := fun h => hf.2 (h.symm ▸ hu)
      let joint (i : Fin r.n) := if u ∈ r.active i ∧ far u ∈ r.active i then r.weight i else 0
      let m := ∑ i, joint i
      have hm : ε ≤ m := by
        have hsum := Finset.sum_le_sum (s := Finset.univ) (fun (i : Fin r.n) _ =>
          show (if u ∈ r.active i then r.weight i else 0) +
              (if far u ∈ r.active i then r.weight i else 0) ≤ r.weight i + joint i by
            by_cases ha : u ∈ r.active i <;> by_cases hb : far u ∈ r.active i <;>
              simp [joint, ha, hb, r.nonneg])
        simp only [Finset.sum_add_distrib] at hsum
        change PacketMass r.weight {i | u ∈ r.active i} +
          PacketMass r.weight {i | far u ∈ r.active i} ≤ (∑ i, r.weight i) + m at hsum
        rw [r.marginal u (hU hu), r.marginal _ hf.1, r.total] at hsum
        linarith only [hsum]
      -- Select a constant proportion of the old joint event (zero if it has no mass).
      let s (i : Fin r.n) := (ε / m) * joint i
      have hm₀ := he.trans hm
      have hscale : ε / m ≤ 1 := by
        rcases hm₀.eq_or_lt with h | h
        · simp [← h]
        · exact (div_le_one h).mpr hm
      have hs (i) : 0 ≤ s i ∧ s i ≤ r.weight i := by
        by_cases h : u ∈ r.active i ∧ far u ∈ r.active i
        · simp only [s, joint, if_pos h]
          exact ⟨mul_nonneg (div_nonneg he hm₀) (r.nonneg i),
            (mul_le_mul_of_nonneg_right hscale (r.nonneg i)).trans_eq (one_mul _)⟩
        · simp [s, joint, h, r.nonneg]
      have hsTotal : ∑ i, s i = ε := by
        change ∑ i, (ε / m) * joint i = ε
        rw [← Finset.mul_sum]
        change ε / m * m = ε
        by_cases hz : m = 0
        · have hez := le_antisymm (hm.trans_eq hz) he
          simp [hez]
        · exact div_mul_cancel₀ _ hz
      let L (i : Fin r.n) := if far u ∈ r.active i then r.active i else insert u (r.active i)
      let R (i : Fin r.n) :=
        if far u ∈ r.active i then r.active i \ {u} else insert u (r.active i)
      let B := Fin.append L R
      let z := Fin.append s (fun i => r.weight i - s i)
      have copyL {v : V} (hv : v ≠ u) (i) : v ∈ L i ↔ v ∈ r.active i := by
        by_cases h : far u ∈ r.active i <;> simp [L, h, hv]
      have copyR {v : V} (hv : v ≠ u) (i) : v ∈ R i ↔ v ∈ r.active i := by
        by_cases h : far u ∈ r.active i <;> simp [R, h, hv]
      have pairs (g : Fin (r.n + r.n) → ℚ) :
          ∑ j, g j = ∑ i : Fin r.n, (g (Fin.castAdd r.n i) + g (Fin.natAdd r.n i)) := by
        rw [Fin.sum_univ_add, Finset.sum_add_distrib]
      have mass (D : Set V → Prop) : PacketMass z {j | D (B j)} =
          ∑ i, ((if D (L i) then s i else 0) +
            (if D (R i) then r.weight i - s i else 0)) := by
        rw [PacketMass, pairs]
        simp only [B, z, Set.mem_ofPred_eq, Fin.append_left, Fin.append_right]
      have copied (D : Set V → Prop)
          (hL : ∀ i, D (L i) ↔ D (r.active i)) (hR : ∀ i, D (R i) ↔ D (r.active i)) :
          PacketMass z {j | D (B j)} = PacketMass r.weight {i | D (r.active i)} := by
        rw [mass, PacketMass]
        apply Finset.sum_congr rfl
        intro i _
        by_cases h : D (r.active i) <;> simp [hL i, hR i, h]
      -- With the far neighbor absent, the inserted arm cannot lie on a cycle.
      have insertForest (i) (h : far u ∉ r.active i) :
          (G.induce (insert u (r.active i))).IsAcyclic := by
        let A := insert u (r.active i)
        have nbr (v : A) (hv : G.Adj u v.val) : v.val = e := by
          have hin : v.val ∈ G.neighborSet u := hv
          rw [hNbr] at hin
          apply (Set.mem_insert_iff.mp hin).resolve_right
          intro heq
          have hnot : far u ∉ A := by simp [A, h, hfu]
          exact hnot ((Set.mem_singleton_iff.mp heq) ▸ v.property)
        intro x c hc
        have noArm (y : A) (hy : y.val = u) (d : (G.induce A).Walk y y) (hd : d.IsCycle) :
            False := by
          have hs : G.Adj y.val d.snd.val := d.adj_snd hd.not_nil
          have hp : G.Adj y.val d.penultimate.val := (d.adj_penultimate hd.not_nil).symm
          rw [hy] at hs hp
          exact hd.snd_ne_penultimate (Subtype.ext ((nbr _ hs).trans (nbr _ hp).symm))
        let emb := SimpleGraph.Embedding.induce (G := G) A
        let c' := c.map emb.toHom
        have hc' : c'.IsCycle := hc.map emb.injective
        have supp : ∀ y ∈ c'.support, y ∈ r.active i := by
          intro y hy
          rw [SimpleGraph.Walk.support_map] at hy
          obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hy
          exact (Set.mem_insert_iff.mp v.property).resolve_left
            (fun heq => noArm v heq (c.rotate v hv) (hc.rotate hv))
        apply r.forest i (c'.induce _ supp)
        apply SimpleGraph.Walk.IsCycle.of_map (f := (SimpleGraph.Embedding.induce _).toHom)
        simpa using hc'
      have hcomp : (∑ i, if far u ∈ r.active i then 0 else r.weight i) = 1 - ε := by
        have eqn : (∑ i, if far u ∈ r.active i then 0 else r.weight i) +
            PacketMass r.weight {i | far u ∈ r.active i} = ∑ i, r.weight i := by
          rw [PacketMass, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro i _
          by_cases h : far u ∈ r.active i <;> simp [h]
        rw [r.marginal _ hf.1, r.total] at eqn
        linarith only [eqn]
      have hmarg : PacketMass z {j | u ∈ B j} = 1 := by
        rw [mass (fun A => u ∈ A)]
        calc
          _ = ∑ i, ((if far u ∈ r.active i then 0 else r.weight i) + s i) := by
            apply Finset.sum_congr rfl
            intro i _
            by_cases h : far u ∈ r.active i <;> by_cases ha : u ∈ r.active i <;>
              simp [L, R, s, joint, h, ha]
          _ = 1 := by rw [Finset.sum_add_distrib, hcomp, hsTotal]; ring
      have hjoint : PacketMass z {j | u ∈ B j ∧ far u ∈ B j} = ε := by
        rw [mass (fun A => u ∈ A ∧ far u ∈ A)]
        refine Eq.trans ?_ hsTotal
        apply Finset.sum_congr rfl
        intro i _
        by_cases h : far u ∈ r.active i <;> by_cases ha : u ∈ r.active i <;>
          simp [L, R, s, joint, h, ha, hfu]
      let q : ForestPackets G (2 - ε) S := {
        n := r.n + r.n
        active := B
        weight := z
        nonneg := by
          intro j
          refine Fin.addCases (fun i => ?_) (fun i => ?_) j
          · simpa only [z, Fin.append_left] using (hs i).1
          · simpa only [z, Fin.append_right] using sub_nonneg.mpr (hs i).2
        total := by
          rw [pairs]
          simpa [-Fin.natAdd_eq_addNat, z, Fin.append_left, Fin.append_right] using r.total
        inside := by
          intro j
          refine Fin.addCases (fun i => ?_) (fun i => ?_) j
          · simp only [B, Fin.append_left, L]
            split
            · exact r.inside i
            · exact Set.insert_subset (hU hu) (r.inside i)
          · simp only [B, Fin.append_right, R]
            split
            · exact Set.sdiff_subset.trans (r.inside i)
            · exact Set.insert_subset (hU hu) (r.inside i)
        forest := by
          intro j
          refine Fin.addCases (fun i => ?_) (fun i => ?_) j
          · rw [show B (Fin.castAdd r.n i) = L i from Fin.append_left ..]
            by_cases h : far u ∈ r.active i
            · rw [show L i = r.active i from if_pos h]
              exact r.forest i
            · rw [show L i = insert u (r.active i) from if_neg h]
              exact insertForest i h
          · rw [show B (Fin.natAdd r.n i) = R i from Fin.append_right ..]
            by_cases h : far u ∈ r.active i
            · rw [show R i = r.active i \ {u} from if_pos h]
              exact (r.forest i).embedding (G.induceHomOfLE Set.sdiff_subset)
            · rw [show R i = insert u (r.active i) from if_neg h]
              exact insertForest i h
        marginal := by
          intro a ha
          by_cases h : a = u
          · subst a
            exact hmarg
          · exact (copied (fun A => a ∈ A) (copyL h) (copyR h)).trans (r.marginal _ ha) }
      refine ⟨q, fun a ha => ?_⟩
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact hjoint
      · have hau : a ≠ u := fun h => huT (h ▸ ha)
        have hfa : far a ≠ u := fun h => (hfar a (hOld a ha)).1.2 (h.symm ▸ hu)
        exact (copied (fun A => a ∈ A ∧ far a ∈ A)
          (fun i => and_congr (copyL hau i) (copyL hfa i))
          (fun i => and_congr (copyR hau i) (copyR hfa i))).trans (hr a ha)
  obtain ⟨q, hq⟩ := normalize U.toFinset (fun _ ha => Set.mem_toFinset.mp ha)
  exact ⟨q, fun a ha => hq a (Set.mem_toFinset.mpr ha)⟩
