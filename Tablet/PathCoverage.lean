import Tablet.PathDemand
import Tablet.PacketMass

open scoped BigOperators

-- [TABLET NODE: PathCoverage]
theorem PathCoverage {V : Type*} {c a b : V}
    (hc : c ∉ ({a, b} : Set V))
    {n : ℕ} {ε : ℚ} (he₀ : 0 ≤ ε) (he : ε ≤ 1 / 324) (w : Fin n → ℚ)
    (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 2 - ε)
    (L O : Fin n → Set V) (hL : ∀ i, c ∈ L i) (hO : ∀ i, O i ⊆ L i)
    (hmc : PacketMass w {i | c ∈ O i} = 1)
    (hme : ∀ e ∈ ({a, b} : Set V), let β := PacketMass w {i | e ∉ L i}
      β ≤ 1 - ε ∧ PacketMass w {i | e ∈ O i} ≤ 2 + 6 * ε - 2 * β) :
    ∀ v ∈ ({c, a, b} : Set V), 1 ≤ ∑ i, w i * PathDemand c (L i) (O i)
      (∃ e ∈ ({a, b} : Set V), e ∈ O i ∧ 1 - 17 * ε < PacketMass w {j | e ∉ L j}) v := by
-- BODY
  sorry
