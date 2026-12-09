import Tablet.PlaneDrawable

-- [TABLET NODE: InducedPlanarGirth]
theorem InducedPlanarGirth {V : Type*} {G : SimpleGraph V} (S : Set V)
    (hp : PlaneDrawable G) (hg : 5 ≤ G.egirth) :
    PlaneDrawable (G.induce S) ∧ 5 ≤ (G.induce S).egirth := by
-- BODY
  rcases hp with ⟨p, arc, hp, hedge, hdisj⟩
  constructor
  · refine ⟨fun v => p v, fun u v => arc u v, hp.comp Subtype.val_injective, ?_, ?_⟩
    · intro u v huv
      obtain ⟨hcont, hinj, h0, h1, hinter⟩ := hedge u v huv
      exact ⟨hcont, hinj, h0, h1, hinter.mono_right (by rintro _ ⟨x, rfl⟩; exact ⟨x, rfl⟩)⟩
    · intro u v x y huv hxy hne
      refine hdisj u v x y huv hxy (fun h => hne ?_)
      rcases h with ⟨hux, hvy⟩ | ⟨huy, hvx⟩
      · exact Or.inl ⟨Subtype.ext hux, Subtype.ext hvy⟩
      · exact Or.inr ⟨Subtype.ext huy, Subtype.ext hvx⟩
  · rw [SimpleGraph.le_egirth] at hg ⊢
    intro u w hw
    let f := SimpleGraph.Embedding.induce (G := G) S
    simpa using hg (f u) (w.map f.toHom) (hw.map f.injective)
