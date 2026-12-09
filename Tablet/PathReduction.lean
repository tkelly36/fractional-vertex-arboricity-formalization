import Tablet.StarReduction
import Tablet.LightVertex
import Tablet.ArmNormalization
import Tablet.PathJointLists
import Tablet.PathUnitAllocation
import Tablet.PathCoverage
import Tablet.PacketRestriction

-- [TABLET NODE: PathReduction]
theorem PathReduction {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {ε : ℚ} (he₀ : 0 ≤ ε) (he : ε ≤ 1 / 324) (hg : 5 ≤ G.egirth)
    (hd : ∀ v, 2 ≤ G.degree v) (hcrit : PacketCritical G (2 - ε))
    (c : V) (hc : G.degree c = 3) :
    ¬ ∃ a b, G.Adj c a ∧ G.Adj c b ∧ a ≠ b ∧ LightVertex G a ∧ LightVertex G b := by
-- BODY
  sorry
