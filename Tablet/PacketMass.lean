import Tablet.Preamble

open scoped BigOperators

-- [TABLET NODE: PacketMass]
noncomputable def PacketMass {I : Type*} [Fintype I] (w : I → ℚ) (S : Set I) : ℚ :=
-- BODY
  open Classical in
  ∑ i, if i ∈ S then w i else 0
