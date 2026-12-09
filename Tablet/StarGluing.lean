import Tablet.StarConfiguration
import Tablet.OffshootMask

-- [TABLET NODE: StarGluing]
theorem StarGluing {V : Type*} [Finite V] {G : SimpleGraph V}
    {c : V} {D : Set V} {far : V → V}
    (hstar : StarConfiguration G c D far) {W L O A : Set V}
    (hW : W ⊆ (insert c D)ᶜ) (hf : (G.induce W).IsAcyclic)
    (hL : L ⊆ insert c D)
    (hcenter : c ∈ L → (G.induce (insert c W)).IsAcyclic)
    (hmarkc : c ∈ L → (∃ x ∈ W, G.Adj c x) → c ∈ O)
    (hmarkd : ∀ u ∈ D, far u ∈ W → u ∈ O)
    (hA : OffshootMask G L O A) : (G.induce (W ∪ A)).IsAcyclic := by
-- BODY
  sorry
