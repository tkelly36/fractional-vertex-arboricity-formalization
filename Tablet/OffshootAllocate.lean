import Tablet.OffshootMask
import Tablet.PacketTrim

open scoped BigOperators

-- [TABLET NODE: OffshootAllocate]
theorem OffshootAllocate {V : Type*} [Finite V] {G : SimpleGraph V}
    {n : ℕ} {k : ℚ} (S : Set V) (w : Fin n → ℚ)
    (W L O : Fin n → Set V) (d : Fin n → V → ℚ)
    (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = k)
    (hW : ∀ i, W i ⊆ Sᶜ)
    (hL : ∀ i, L i ⊆ S) (hO : ∀ i, O i ⊆ L i)
    (hd : ∀ i v, 0 ≤ d i v)
    (hold : ∀ v ∉ S, PacketMass w {i | v ∈ W i} = 1)
    (hlocal : ∀ i, ∃ t : ℕ, 0 < t ∧ ∃ A : Fin t → Set V,
      (∀ j, OffshootMask G (L i) (O i) (A j)) ∧
      ∀ v, d i v ≤ PacketMass (fun _ : Fin t => (1 : ℚ) / t) {j | v ∈ A j})
    (hcover : ∀ v ∈ S, 1 ≤ ∑ i, w i * d i v)
    (hglue : ∀ i A, OffshootMask G (L i) (O i) A → (G.induce (W i ∪ A)).IsAcyclic) :
    Nonempty (ForestPackets G k Set.univ) := by
-- BODY
  sorry
