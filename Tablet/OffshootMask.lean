import Tablet.Preamble

-- [TABLET NODE: OffshootMask]
def OffshootMask {V : Type*} (G : SimpleGraph V) (L O A : Set V) : Prop :=
-- BODY
  A ⊆ L ∧ (G.induce A).IsAcyclic ∧
    ∀ x y : A, (x : V) ∈ O → (y : V) ∈ O → x ≠ y →
      ¬ (G.induce A).Reachable x y
