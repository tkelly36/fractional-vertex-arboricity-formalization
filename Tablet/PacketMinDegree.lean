import Tablet.PacketCritical
import Tablet.PacketTrim

-- [TABLET NODE: PacketMinDegree]
theorem PacketMinDegree {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℚ} (hk : 1 ≤ k) (h : PacketCritical G k) :
    ∀ v, 2 ≤ G.degree v := by
-- BODY
  sorry
