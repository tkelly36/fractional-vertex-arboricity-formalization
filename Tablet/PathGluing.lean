import Tablet.LightPathConfiguration
import Tablet.OffshootMask

-- [TABLET NODE: PathGluing]
theorem PathGluing {V : Type*} [Finite V] {G : SimpleGraph V}
    {c a b z : V} {x y far : V → V} {arms : V → Set V}
    (hpath : LightPathConfiguration G c a b z x y far arms)
    {W R L O A : Set V}
    (hW : W ⊆ ({c, a, b} : Set V)ᶜ) (hR : R ⊆ ({a, b} : Set V))
    (hf : (G.induce (W ∪ R)).IsAcyclic) (hL : L ⊆ insert c R)
    (hmc : c ∈ L → z ∈ W → c ∈ O)
    (hme : ∀ e ∈ R, (x e ∈ W ∨ y e ∈ W ∨
      ∃ u ∈ arms e, u ∈ W ∧ far u ∈ W) → e ∈ O)
    (hA : OffshootMask G L O A) :
    (G.induce (W ∪ A)).IsAcyclic := by
-- BODY
  sorry
