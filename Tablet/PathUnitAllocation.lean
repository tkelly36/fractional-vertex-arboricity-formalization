import Tablet.LightPathConfiguration
import Tablet.OffshootMask
import Tablet.PacketMass
import Tablet.PathDemand

-- [TABLET NODE: PathUnitAllocation]
theorem PathUnitAllocation {V : Type*} [Finite V] {G : SimpleGraph V}
    {c a b z : V} {x y far : V → V} {arms : V → Set V}
    (hpath : LightPathConfiguration G c a b z x y far arms)
    {L O : Set V} (hL : L ⊆ ({c, a, b} : Set V)) (hO : O ⊆ L) (exceptional : Prop) :
    ∃ A : Fin 5 → Set V, (∀ j, OffshootMask G L O (A j)) ∧
      ∀ v, PathDemand c L O exceptional v ≤
        PacketMass (fun _ : Fin 5 => (1 : ℚ) / 5) {j | v ∈ A j} := by
-- BODY
  sorry
