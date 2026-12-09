import Tablet.StarConfiguration
import Tablet.OffshootMask
import Tablet.StarDemand
import Tablet.PacketMass

-- [TABLET NODE: StarUnitAllocation]
theorem StarUnitAllocation {V : Type*} [Finite V] {G : SimpleGraph V}
    {c : V} {D : Set V} {far : V → V} (hstar : StarConfiguration G c D far)
    {L O : Set V} (hL : L ⊆ insert c D) (hO : O ⊆ L) (exceptional : Prop) :
    ∃ A : Fin 7 → Set V, (∀ j, OffshootMask G L O (A j)) ∧
      ∀ v, StarDemand c L O exceptional v ≤
        PacketMass (fun _ : Fin 7 => (1 : ℚ) / 7) {j | v ∈ A j} := by
-- BODY
  sorry
