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
  classical
  let B : Set (Fin n) := {i | c ∉ L i}
  let M : Set (Fin n) := {i | c ∈ O i}
  let E : Prop := 1 - 7 * ε / 5 < PacketMass w B
  change PacketMass w B ≤ 1 - ε at hβ
  change PacketMass w M ≤ 2 - 2 * PacketMass w B at hm
  let part (S : Set (Fin n)) (i : Fin n) := if i ∈ S then w i else 0
  -- Sum a pointwise demand identity with losses on two packet classes.
  have account (d : Fin n → ℚ) (S T : Set (Fin n)) (a b : ℚ)
      (h : ∀ i, w i * d i = w i - part S i * a - part T i * b) :
      ∑ i, w i * d i = 2 - ε - PacketMass w S * a - PacketMass w T * b := by
    calc
      _ = ∑ i, (w i - part S i * a - part T i * b) :=
        Finset.sum_congr rfl fun i _ => h i
      _ = _ := by
        rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
          ← Finset.sum_mul, ht]
        rfl
  intro v hv
  change 1 ≤ ∑ i, w i * StarDemand c (L i) (O i) E v
  rcases Set.mem_insert_iff.mp hv with h | hv
  · subst v
    rw [account _ B M 1 (if E then 0 else 1 / 7) (by
      intro i
      by_cases marked : c ∈ O i
      · have avail := hO i marked
        by_cases exc : E <;> simp [StarDemand, part, B, M, marked, avail, exc]
        ring
      · by_cases avail : c ∈ L i <;> simp [StarDemand, part, B, M, marked, avail])]
    by_cases exc : E
    · simp only [if_pos exc, mul_zero, sub_zero, mul_one]
      linarith only [hβ]
    · simp only [if_neg exc, mul_one]
      have ord : PacketMass w B ≤ 1 - 7 * ε / 5 := le_of_not_gt exc
      linarith only [ord, hm]
  · have hvc : v ≠ c := fun h => hc (h ▸ hv)
    let N : Set (Fin n) := {i | v ∈ O i}
    have unit : PacketMass w N = 1 := hleaf v hv
    have overlap : PacketMass w (N ∩ M) ≤ PacketMass w M := by
      unfold PacketMass
      apply Finset.sum_le_sum
      intro i _
      by_cases marked : v ∈ O i <;> by_cases center : c ∈ O i <;>
        simp [N, M, marked, center, hw]
    rw [account _ N (N ∩ M) (6 / 7) (if E then 1 / 7 else 0) (by
      intro i
      have avail := hD i hv
      by_cases marked : v ∈ O i <;> by_cases center : c ∈ O i <;> by_cases exc : E <;>
        simp [StarDemand, part, N, M, marked, center, exc, hvc, avail] <;> ring), unit]
    by_cases exc : E
    · simp only [if_pos exc, one_mul]
      change 1 - 7 * ε / 5 < PacketMass w B at exc
      linarith only [overlap, hm, exc, he]
    · simp only [if_neg exc, one_mul, mul_zero, sub_zero]
      linarith only [he]
