import Tablet.StarDemand
import Tablet.PacketMass

open scoped BigOperators

-- [TABLET NODE: StarCoverage]
theorem StarCoverage {V : Type*} {c : V} {D : Set V} (hc : c ∉ D)
    {n : ℕ} {ε : ℚ} (he : ε ≤ 5 / 49) (w : Fin n → ℚ)
    (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 2 - ε)
    (L O : Fin n → Set V) (hO : ∀ i, O i ⊆ L i) (hD : ∀ i, D ⊆ L i)
    (hleaf : ∀ u ∈ D, PacketMass w {i | u ∈ O i} = 1)
    (hβ : PacketMass w {i | c ∉ L i} ≤ 1 - ε)
    (hm : PacketMass w {i | c ∈ O i} ≤ 2 - 2 * PacketMass w {i | c ∉ L i}) :
    ∀ v ∈ insert c D, 1 ≤ ∑ i, w i * StarDemand c (L i) (O i)
      (1 - 7 * ε / 5 < PacketMass w {j | c ∉ L j}) v := by
-- BODY
  sorry
