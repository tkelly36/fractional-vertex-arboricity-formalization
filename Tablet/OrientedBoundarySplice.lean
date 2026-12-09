import Tablet.Preamble
import Mathlib.GroupTheory.Perm.Cycle.Type

open Equiv.Perm

-- [TABLET NODE: OrientedBoundarySplice]
theorem OrientedBoundarySplice {D : Type*} [Fintype D] [DecidableEq D]
    (π : Equiv.Perm D) {a b : D} (hne : a ≠ b) :
    let count := fun τ : Equiv.Perm D =>
      τ.cycleFactorsFinset.card + (Finset.univ.filter fun d => τ d = d).card
    let π' := π * Equiv.swap a b
    (π.SameCycle a b → count π' = count π + 1) ∧
    (¬ π.SameCycle a b → count π = count π' + 1) := by
-- BODY
  classical
  let fixed (τ : Equiv.Perm D) := Finset.univ.filter fun d => τ d = d
  let allC (τ : Equiv.Perm D) := τ.cycleFactorsFinset.disjSum (fixed τ)
  let code (τ : Equiv.Perm D) (d : D) : Equiv.Perm D ⊕ D :=
    if τ d = d then .inr d else .inl (τ.cycleOf d)
  let holds (c : Equiv.Perm D ⊕ D) (d : D) : Prop :=
    c.elim (fun f => d ∈ f.support) (fun x => d = x)
  let miss (τ : Equiv.Perm D) := (allC τ).filter fun c => ¬holds c a ∧ ¬holds c b
  let σ := π * Equiv.swap a b
  have memCode (τ : Equiv.Perm D) (d : D) : code τ d ∈ allC τ := by
    by_cases h : τ d = d
    · simp [code, allC, fixed, h]
    · simp [code, allC, h, cycleOf_mem_cycleFactorsFinset_iff, mem_support]
  have has (τ : Equiv.Perm D) (c) (hc : c ∈ allC τ) (d : D) :
      holds c d ↔ c = code τ d := by
    cases c with
    | inl g =>
      have hg : g ∈ τ.cycleFactorsFinset := Finset.inl_mem_disjSum.mp hc
      by_cases h : τ d = d
      · have hd : d ∉ g.support := fun hd =>
          mem_support.mp (mem_cycleFactorsFinset_support_le hg hd) h
        simp [holds, code, h, notMem_support.mp hd]
      · simp [holds, code, h, eq_cycleOf_of_mem_cycleFactorsFinset_iff τ g hg d]
    | inr x =>
      have hx : τ x = x := (Finset.mem_filter.mp (Finset.inr_mem_disjSum.mp hc)).2
      by_cases h : d = x
      · subst d; simp [holds, code, hx]
      · by_cases hd : τ d = d <;> simp [holds, code, hd, h, Ne.symm h]
  have eqcode (τ : Equiv.Perm D) : code τ a = code τ b ↔ τ.SameCycle a b := by
    by_cases ha : τ a = a
    · have hs : ¬τ.SameCycle a b := fun hs => hne (hs.eq_of_left ha)
      by_cases hb : τ b = b <;> simp [code, ha, hb, hne, hs]
    · by_cases hb : τ b = b
      · have hs : ¬τ.SameCycle a b := fun hs => hne (hs.eq_of_right hb)
        simp [code, ha, hb, hs]
      · simp [code, ha, hb, sameCycle_iff_cycleOf_eq_of_mem_support
          (mem_support.mpr ha) (mem_support.mpr hb)]
  have decomp (τ : Equiv.Perm D) : (allC τ).card =
      (miss τ).card + (if τ.SameCycle a b then 1 else 2) := by
    let P : Finset (Equiv.Perm D ⊕ D) := {code τ a, code τ b}
    have union : allC τ = miss τ ∪ P := by
      ext c
      simp only [miss, P, Finset.mem_union, Finset.mem_filter, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro h
        rw [has τ c h a, has τ c h b]
        tauto
      · rintro (⟨hc, _⟩ | rfl | rfl)
        · exact hc
        · exact memCode ..
        · exact memCode ..
    have dis : Disjoint (miss τ) P := by
      apply Finset.disjoint_left.mpr
      intro c hc
      obtain ⟨hm, h₁, h₂⟩ := Finset.mem_filter.mp hc
      simpa [P, ← has τ c hm a, ← has τ c hm b] using And.intro h₁ h₂
    rw [union, Finset.card_union_of_disjoint dis]
    by_cases h : τ.SameCycle a b
    · simp [P, (eqcode τ).mpr h, h]
    · rw [if_neg h, Finset.card_pair ((eqcode τ).not.mpr h)]
  have unchanged (x : D) (ha : x ≠ a) (hb : x ≠ b) : σ x = π x := by
    simp [σ, Equiv.swap_apply_of_ne_of_ne ha hb]
  have rest : miss π = miss σ := by
    ext c
    cases c with
    | inl g =>
      simp only [miss, allC, Finset.mem_filter, Finset.inl_mem_disjSum, holds, Sum.elim_inl,
        mem_cycleFactorsFinset_iff]
      constructor <;> rintro ⟨⟨hg, hstep⟩, ha, hb⟩ <;> refine ⟨⟨hg, ?_⟩, ha, hb⟩ <;>
        intro x hx <;> simpa only [unchanged x (fun h => ha (h ▸ hx)) (fun h => hb (h ▸ hx))]
          using hstep x hx
    | inr x =>
      simp only [miss, allC, fixed, Finset.mem_filter, Finset.inr_mem_disjSum, holds,
        Sum.elim_inr, Finset.mem_univ, true_and]
      constructor <;> rintro ⟨hx, ha, hb⟩ <;>
        exact ⟨by simpa only [unchanged x (Ne.symm ha) (Ne.symm hb)] using hx, ha, hb⟩
  -- A transposition changes sign, ruling out equal total orbit counts.
  have parity (τ : Equiv.Perm D) :
      sign τ = (-1 : ℤˣ) ^ (Fintype.card D + (allC τ).card) := by
    have comp : fixed τ = τ.supportᶜ := by
      ext x; simp [fixed, mem_support]
    have total := Finset.card_compl_add_card τ.support
    rw [← comp] at total
    have expo : Fintype.card D + (allC τ).card =
        (τ.support.card + τ.cycleFactorsFinset.card) + 2*(fixed τ).card := by
      simp only [allC, Finset.card_disjSum]; omega
    rw [sign_of_cycleType, sum_cycleType, expo, pow_add _ _ (2*(fixed τ).card),
      pow_mul, neg_one_sq, one_pow, mul_one]
    simp [cycleType_def]
  have different : (allC π).card ≠ (allC σ).card := by
    intro eq
    have hs := (parity π).trans ((eq ▸ parity σ).symm)
    change sign π = sign (π * Equiv.swap a b) at hs
    rw [map_mul, sign_swap hne] at hs
    have bad : (1 : ℤˣ) = -1 := mul_left_cancel ((mul_one _).trans hs)
    exact (by decide : (1 : ℤˣ) ≠ -1) bad
  have old := decomp π
  have new := decomp σ
  rw [rest] at old
  suffices h : (π.SameCycle a b → (allC σ).card = (allC π).card + 1) ∧
      (¬π.SameCycle a b → (allC π).card = (allC σ).card + 1) by
    simpa only [allC, fixed, σ, Finset.card_disjSum] using h
  constructor <;> intro h <;> by_cases h' : σ.SameCycle a b <;>
    simp only [h, h', if_true, if_false] at old new <;> omega
