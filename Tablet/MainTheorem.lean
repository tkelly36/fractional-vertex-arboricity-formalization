import Tablet.FractionalArborization
import Tablet.FractionalVertexArboricity
import Tablet.PlaneDrawable
import Tablet.InducedPlanarGirth
import Tablet.PlanarSparse
import Tablet.Discharging
import Tablet.MinimalPacketObstruction
import Tablet.PacketMinDegree
import Tablet.PacketRealization
import Tablet.PathReduction
import Tablet.StarReduction
import Mathlib.Tactic.NormNum

-- [TABLET NODE: MainTheorem]
theorem MainTheorem {V : Type*} [Finite V] (G : SimpleGraph V)
    (hp : PlaneDrawable G) (hg : 5 ≤ G.egirth) :
    FractionalVertexArboricity G ≤ (2 : ℝ) - 1 / 324 := by
-- BODY
  classical
  let ε : ℚ := 1 / 324
  have he₀ : 0 ≤ ε := by norm_num [ε]
  have he₁ : ε ≤ 5 / 49 := by norm_num [ε]
  have hk : 1 ≤ 2 - ε := by norm_num [ε]
  have hpackets : Nonempty (ForestPackets G (2 - ε) Set.univ) := by
    by_contra hbad
    obtain ⟨S, ⟨v, hv⟩, hcrit⟩ := MinimalPacketObstruction (le_trans (by norm_num) hk) hbad
    let _ : Fintype S := Fintype.ofFinite S
    let _ : Nonempty S := ⟨⟨v, hv⟩⟩
    let H := G.induce S
    have hd : ∀ u, 2 ≤ H.degree u := PacketMinDegree hk hcrit
    obtain ⟨hpH, hgH⟩ := InducedPlanarGirth S hp hg
    rcases Discharging (PlanarSparse hpH hgH hd) with
      ⟨x, hx⟩ | ⟨x, y, hxy, hx, hy⟩ | ⟨x, hx₃, hx₉, heff⟩ |
      ⟨x, a, b, hx, hxa, hxb, hab, ha, hb⟩
    · exact (not_le_of_gt (hd x)) hx
    · have heff : EffectiveDegree H x ≤ 2 :=
        (Finset.card_filter_le _ _).trans_eq hx
      have hbig := StarReduction he₁ hgH hd hcrit x heff ⟨y, hxy, hy⟩
      rw [hx] at hbig
      exact (by decide : ¬ 10 ≤ 2) hbig
    · have hneighbor : ∃ y, H.Adj x y ∧ H.degree y = 2 := by
        by_contra! hn
        have hfilter : (H.neighborFinset x).filter (fun y => 3 ≤ H.degree y) =
            H.neighborFinset x := Finset.filter_eq_self.mpr fun y hy => by
          have hne := hn y (H.mem_neighborFinset x y |>.mp hy)
          have hdy := hd y
          omega
        change ((H.neighborFinset x).filter (fun y => 3 ≤ H.degree y)).card ≤ 2 at heff
        rw [hfilter, ← SimpleGraph.degree] at heff
        change 3 ≤ H.degree x at hx₃
        omega
      exact (not_le_of_gt (StarReduction he₁ hgH hd hcrit x heff hneighbor)) hx₉
    · exact PathReduction he₀ (by rfl) hgH hd hcrit x hx ⟨a, b, hxa, hxb, hab, ha, hb⟩
  obtain ⟨p⟩ := hpackets
  have hreal : ((2 - ε : ℚ) : ℝ) = 2 - 1 / 324 := by norm_num [ε]
  have harb := PacketRealization p
  rw [hreal] at harb
  exact csInf_le ⟨0, fun _ h => le_of_lt h.1⟩ ⟨by norm_num, harb⟩
