import Tablet.PacketCritical

-- [TABLET NODE: MinimalPacketObstruction]
theorem MinimalPacketObstruction {V : Type*} [Finite V] {G : SimpleGraph V} {k : ℚ}
    (hk : 0 ≤ k) (h : ¬ Nonempty (ForestPackets G k Set.univ)) :
    ∃ S : Set V, S.Nonempty ∧ PacketCritical (G.induce S) k := by
-- BODY
  classical
  let P (n : ℕ) := ∃ S : Set V, S.ncard = n ∧ ¬ Nonempty (ForestPackets G k S)
  have hex : ∃ n, P n := ⟨_, Set.univ, rfl, h⟩
  obtain ⟨S, hcard, hbad⟩ := Nat.find_spec hex
  have good (T : Set V) (hlt : T ⊂ S) : Nonempty (ForestPackets G k T) := by
    by_contra hT
    exact Nat.find_min hex (hcard ▸ Set.ncard_lt_ncard hlt) ⟨T, rfl, hT⟩
  have hne : S.Nonempty := by
    by_contra hS
    rw [Set.not_nonempty_iff_eq_empty.mp hS] at hbad
    exact hbad ⟨{
      n := 1
      weight := fun _ => k
      active := fun _ => ∅
      nonneg := fun _ => hk
      total := by simp
      inside := fun _ => Set.Subset.rfl
      forest := fun _ => SimpleGraph.IsAcyclic.of_subsingleton
      marginal := by simp }⟩
  let f : S → V := Subtype.val
  have hf : Function.Injective f := Subtype.val_injective
  have hi (A : Set S) : (G.induce S).induce A ≃g G.induce (f '' A) :=
    { toEquiv := Equiv.Set.image f A hf
      map_rel_iff' := Iff.rfl }
  have hrange : f '' (Set.univ : Set S) = S := by
    exact Set.image_univ.trans Subtype.range_coe
  refine ⟨S, hne, ?_, ?_⟩
  · rintro ⟨p⟩
    apply hbad
    rw [← hrange]
    exact ⟨{
      n := p.n
      weight := p.weight
      active := fun i => f '' p.active i
      nonneg := p.nonneg
      total := p.total
      inside := fun i => Set.image_mono (p.inside i)
      forest := fun i => (hi (p.active i)).isAcyclic_iff.mp (p.forest i)
      marginal := by
        rintro _ ⟨v, hv, rfl⟩
        have hmem : {i | f v ∈ f '' p.active i} = {i | v ∈ p.active i} := by
          ext i
          constructor
          · rintro ⟨u, hu, heq⟩
            exact hf heq ▸ hu
          · intro hvi
            exact ⟨v, hvi, rfl⟩
        rw [hmem]
        exact p.marginal v hv }⟩
  · intro T hT
    have hlt : f '' T ⊂ S := by
      have hinj : Set.InjOn f Set.univ := fun _ _ _ _ heq => hf heq
      exact ((hinj.image_ssubset_image_iff (Set.subset_univ T) Set.Subset.rfl).mpr
        (Set.ssubset_univ_iff.mpr hT)).trans_eq hrange
    obtain ⟨p⟩ := good (f '' T) hlt
    have hactive (i : Fin p.n) : f '' (f ⁻¹' p.active i) = p.active i :=
      Set.image_preimage_eq_of_subset (Set.Subset.trans (p.inside i) (Set.image_subset_range _ _))
    exact ⟨{
      n := p.n
      weight := p.weight
      active := fun i => f ⁻¹' p.active i
      nonneg := p.nonneg
      total := p.total
      inside := by
        intro i v hv
        obtain ⟨u, hu, heq⟩ := p.inside i hv
        exact hf heq ▸ hu
      forest := fun i => (hi (f ⁻¹' p.active i)).isAcyclic_iff.mpr (by rw [hactive]; exact p.forest i)
      marginal := fun v hv => p.marginal (f v) (Set.mem_image_of_mem f hv) }⟩
