import Tablet.StarLists
import Tablet.StarUnitAllocation
import Tablet.StarCoverage
import Tablet.OffshootAllocate
import Tablet.PacketCritical
import Tablet.PacketRestriction
import Tablet.EffectiveDegree

-- [TABLET NODE: StarReduction]
theorem StarReduction {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {ε : ℚ} (he : ε ≤ 5 / 49) (hg : 5 ≤ G.egirth) (hd : ∀ v, 2 ≤ G.degree v)
    (hcrit : PacketCritical G (2 - ε)) (c : V)
    (heff : EffectiveDegree G c ≤ 2) (hn : ∃ u, G.Adj c u ∧ G.degree u = 2) :
    10 ≤ G.degree c := by
-- BODY
  sorry
