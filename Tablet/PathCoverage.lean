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
  classical
  let B (v : V) : Set (Fin n) := {i | v ∉ L i}
  let M (v : V) : Set (Fin n) := {i | v ∈ O i}
  let R (e : V) : Set (Fin n) := {i | e ∈ O i ∧ 1 - 17 * ε < PacketMass w (B e)}
  let E : Set (Fin n) := {i | ∃ e ∈ ({a, b} : Set V), i ∈ R e}
  change PacketMass w (M c) = 1 at hmc
  change ∀ e ∈ ({a, b} : Set V), PacketMass w (B e) ≤ 1 - ε ∧
    PacketMass w (M e) ≤ 2 + 6 * ε - 2 * PacketMass w (B e) at hme
  let part (S : Set (Fin n)) (i : Fin n) := if i ∈ S then w i else 0
  -- Sum a baseline demand minus losses on two packet classes.
  have account (d : Fin n → ℚ) (S T : Set (Fin n)) (s x y : ℚ)
      (h : ∀ i, w i * s - part S i * x - part T i * y ≤ w i * d i) :
      (2 - ε) * s - PacketMass w S * x - PacketMass w T * y ≤ ∑ i, w i * d i := by
    calc
      _ = ∑ i, (w i * s - part S i * x - part T i * y) := by
        rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
          ← Finset.sum_mul, ← Finset.sum_mul, ht]
        rfl
      _ ≤ _ := Finset.sum_le_sum fun i _ => h i
  intro v hv
  change 1 ≤ ∑ i, w i * PathDemand c (L i) (O i) (i ∈ E) v
  rcases Set.mem_insert_iff.mp hv with hcenter | hend
  · subst v
    -- Each end contributes at most 40ε to the exceptional union.
    have restricted (e : V) (he' : e ∈ ({a, b} : Set V)) : PacketMass w (R e) ≤ 40 * ε := by
      by_cases large : 1 - 17 * ε < PacketMass w (B e)
      · have eqR : R e = M e := Set.ext fun i => by simp [R, M, large]
        rw [eqR]
        linarith only [(hme e he').2, large]
      · have emptyR : R e = ∅ := Set.ext fun i => by simp [R, large]
        simp [emptyR, PacketMass, he₀]
    have union : E = R a ∪ R b := by
      ext i
      simp [E]
    have excMass : PacketMass w E ≤ 80 * ε := by
      have subadd : PacketMass w E ≤ PacketMass w (R a) + PacketMass w (R b) := by
        rw [union]
        unfold PacketMass
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_le_sum
        intro i _
        by_cases ha : i ∈ R a <;> by_cases hb : i ∈ R b <;>
          simp [ha, hb, hw]
      have ha := restricted a (by simp)
      have hb := restricted b (by simp)
      linarith only [subadd, ha, hb]
    apply le_trans _ (account _ (M c) E (4 / 5) (2 / 5) (4 / 5) ?_)
    · rw [hmc]
      linarith only [he, excMass]
    · intro i
      by_cases mark : c ∈ O i <;> by_cases exc : i ∈ E <;>
        simp [part, M, PathDemand, hL i, mark, exc] <;> linarith only [hw i]
  · have hvc : v ≠ c := fun h => hc (h ▸ hend)
    let loss : ℚ := if 1 - 17 * ε < PacketMass w (B v) then 0 else 2 / 5
    apply le_trans _ (account _ (B v) (M v) 1 1 loss ?_)
    · obtain ⟨hβ, hm⟩ := hme v hend
      by_cases large : 1 - 17 * ε < PacketMass w (B v)
      · simp [loss, large]
        linarith only [hβ]
      · simp [loss, large]
        linarith only [le_of_not_gt large, hm]
    · intro i
      by_cases mark : v ∈ O i
      · have avail := hO i mark
        by_cases large : 1 - 17 * ε < PacketMass w (B v)
        · have exc : i ∈ E := ⟨v, hend, mark, large⟩
          simp [part, B, M, PathDemand, avail, mark, hvc, exc, loss, large]
        · by_cases exc : i ∈ E <;>
            simp [part, B, M, PathDemand, avail, mark, hvc, exc, loss, large] <;>
            linarith only [hw i]
      · by_cases avail : v ∈ L i <;>
          simp [part, B, M, PathDemand, avail, mark, hvc]
