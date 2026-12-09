import Tablet.StarGluing
import Tablet.ForestPackets

-- [TABLET NODE: StarLists]
theorem StarLists {V : Type*} [Finite V] {G : SimpleGraph V}
    {c : V} {D : Set V} {far : V → V} (hstar : StarConfiguration G c D far)
    {ε : ℚ} (p : ForestPackets G (2 - ε) Dᶜ) :
    ∃ L O : Fin p.n → Set V,
      (∀ i, L i ⊆ insert c D ∧ O i ⊆ L i ∧ D ⊆ L i) ∧
      (∀ u ∈ D, PacketMass p.weight {i | u ∈ O i} = 1) ∧
      (let β := PacketMass p.weight {i | c ∉ L i}
       β ≤ 1 - ε ∧ PacketMass p.weight {i | c ∈ O i} ≤ 2 - 2 * β) ∧
      ∀ i A, OffshootMask G (L i) (O i) A →
        (G.induce ((p.active i \ {c}) ∪ A)).IsAcyclic := by
-- BODY
  classical
  let W (i : Fin p.n) := p.active i \ {c}
  let B : Set (Fin p.n) := {i | ¬ (G.induce (insert c (W i))).IsAcyclic}
  let N := (G.neighborSet c \ D).toFinite.toFinset
  let K (i : Fin p.n) := N.filter (fun x => x ∈ W i)
  let L (i : Fin p.n) : Set V := {v | v ∈ D ∨ v = c ∧ i ∉ B}
  let O (i : Fin p.n) : Set V :=
    {v | v ∈ D ∧ far v ∈ W i ∨ v = c ∧ i ∉ B ∧ (K i).Nonempty}
  have hN {x} : x ∈ N ↔ G.Adj c x ∧ x ∉ D := Set.Finite.mem_toFinset _
  have hK {i x} : x ∈ K i ↔ (G.Adj c x ∧ x ∉ D) ∧ x ∈ W i := by
    rw [Finset.mem_filter, hN]
  have hL (i) : L i ⊆ insert c D := by
    intro v hv
    exact Set.mem_insert_iff.mpr (hv.elim Or.inr (fun h => Or.inl h.1))
  have hLc (i) : c ∈ L i ↔ i ∉ B := by simp [L, hstar.1]
  have hOc (i) : c ∈ O i ↔ i ∉ B ∧ (K i).Nonempty := by simp [O, hstar.1]
  have hW (i) : W i ⊆ (insert c D)ᶜ := by
    intro v hv h
    exact (Set.mem_insert_iff.mp h).elim (fun e => hv.2 e) (p.inside i hv.1)
  have hf (i) : (G.induce (W i)).IsAcyclic :=
    (p.forest i).embedding (G.induceHomOfLE Set.sdiff_subset)
  have havail {i} (hi : c ∈ p.active i) : i ∉ B := by
    have he : insert c (W i) = p.active i := by
      ext v
      by_cases h : v = c <;> simp [W, h, hi]
    change ¬ ¬ (G.induce (insert c (W i))).IsAcyclic
    exact not_not_intro (he.symm ▸ p.forest i)
  -- A cycle created by inserting c uses two distinct exterior neighbors of c.
  have hblocked {i} (hi : i ∈ B) : 2 ≤ (K i).card := by
    change ¬ (G.induce (insert c (W i))).IsAcyclic at hi
    unfold SimpleGraph.IsAcyclic at hi
    push Not at hi
    obtain ⟨a, q, hq⟩ := hi
    let e := SimpleGraph.Embedding.induce (G := G) (insert c (W i))
    let r := q.map e.toHom
    have hr : r.IsCycle := hq.map e.injective
    have hs {v} (hv : v ∈ r.support) : v ∈ insert c (W i) := by
      rw [SimpleGraph.Walk.support_map] at hv
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp hv
      exact y.property
    have hc : c ∈ r.support := by
      by_contra hn
      have hw (v) (hv : v ∈ r.support) := (Set.mem_insert_iff.mp (hs hv)).resolve_left
        (fun he => hn (he ▸ hv))
      apply hf i (r.induce (W i) hw)
      apply SimpleGraph.Walk.IsCycle.of_map (f := (SimpleGraph.Embedding.induce _).toHom)
      simpa using hr
    have hsub : r.toSubgraph.neighborSet c ⊆ (K i : Set V) := by
      intro x hx
      have hadj : r.toSubgraph.Adj c x := hx
      have hw := (Set.mem_insert_iff.mp
        (hs (SimpleGraph.Walk.mem_support_of_adj_toSubgraph hadj.symm))).resolve_left hadj.ne.symm
      exact hK.mpr ⟨⟨hadj.adj_sub, p.inside i hw.1⟩, hw⟩
    simpa [hr.ncard_neighborSet_toSubgraph_eq_two hc] using Set.ncard_le_ncard hsub
  refine ⟨L, O, ?_, ?_, ?_, ?_⟩
  · intro i
    exact ⟨hL i, fun _ h => h.elim (fun hd => Or.inl hd.1)
      (fun hc => Or.inr ⟨hc.1, hc.2.1⟩), fun _ => Or.inl⟩
  · intro u hu
    have hfar := (hstar.2.2.2.1 u hu).1
    have hne : far u ≠ c := fun he => hfar (he ▸ Set.mem_insert c D)
    have hu' : u ≠ c := fun he => hstar.1 (he ▸ hu)
    have he : {i | u ∈ O i} = {i | far u ∈ p.active i} := by
      ext i
      simp [O, W, hu, hu', hne]
    rw [he]
    exact p.marginal _ (fun hd => hfar (Set.mem_insert_of_mem c hd))
  · have he : {i | c ∉ L i} = B := by ext i; simp [hLc]
    dsimp only
    rw [he]
    constructor
    · have hsum : PacketMass p.weight B + PacketMass p.weight {i | c ∈ p.active i} ≤
          ∑ i, p.weight i := by
        unfold PacketMass
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_le_sum
        intro i _
        by_cases hc : c ∈ p.active i
        · simp [hc, havail hc]
        · by_cases hb : i ∈ B <;> simp [hc, hb, p.nonneg]
      rw [p.marginal c hstar.1, p.total] at hsum
      linarith
    · -- Sum the active-neighbor count in the other order to use unit marginals.
      have hinc : ∑ i, ((K i).card : ℚ) * p.weight i = (N.card : ℚ) := calc
        _ = ∑ i, ∑ x ∈ N, if x ∈ W i then p.weight i else 0 := by
          apply Finset.sum_congr rfl
          intro i _
          rw [← Finset.sum_filter]
          simp [K, nsmul_eq_mul]
        _ = ∑ x ∈ N, ∑ i, if x ∈ W i then p.weight i else 0 := Finset.sum_comm
        _ = ∑ _x ∈ N, (1 : ℚ) := by
          apply Finset.sum_congr rfl
          intro x hx
          obtain ⟨hadj, hd⟩ := hN.mp hx
          simpa [PacketMass, W, hadj.ne.symm] using p.marginal x hd
        _ = _ := by simp
      have hcount : 2 * PacketMass p.weight B + PacketMass p.weight {i | c ∈ O i} ≤
          ∑ i, ((K i).card : ℚ) * p.weight i := by
        unfold PacketMass
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_le_sum
        intro i _
        by_cases hb : i ∈ B
        · have hk : (2 : ℚ) ≤ (K i).card := by exact_mod_cast hblocked hb
          simpa [hb, hOc] using mul_le_mul_of_nonneg_right hk (p.nonneg i)
        · by_cases hm : (K i).Nonempty
          · have hk : (1 : ℚ) ≤ (K i).card := by exact_mod_cast hm.card_pos
            simpa [hb, hm, hOc] using mul_le_mul_of_nonneg_right hk (p.nonneg i)
          · simp [hb, hm, hOc, mul_nonneg (Nat.cast_nonneg _) (p.nonneg i)]
      have hn : N.card ≤ 2 := by
        simpa only [N, ← Set.ncard_eq_toFinset_card] using hstar.2.2.2.2
      have hn' : (N.card : ℚ) ≤ 2 := by exact_mod_cast hn
      rw [hinc] at hcount
      linarith
  · intro i A hA
    apply StarGluing hstar (hW i) (hf i) (hL i) _ _ _ hA
    · intro hc
      exact of_not_not ((hLc i).mp hc)
    · intro hc ⟨x, hx, hadj⟩
      exact (hOc i).mpr ⟨(hLc i).mp hc, x, hK.mpr ⟨⟨hadj, p.inside i hx.1⟩, hx⟩⟩
    · intro u hu hf'
      exact Or.inl ⟨hu, hf'⟩
