import Tablet.Preamble
import Mathlib.Data.Finset.Sort
import Mathlib.GroupTheory.Perm.Cycle.Factors
import Mathlib.Logic.Equiv.Fin.Rotate

open Equiv.Perm

-- [TABLET NODE: SquareMarkRotation]
theorem SquareMarkRotation {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (inh : ∀ v, ∃ d : H.Dart, d.fst = v) (k : H.Dart → ℝ)
    (distinct : ∀ d e, d.fst = e.fst → k d = k e → d = e) :
    ∃ (n : W → ℕ) (marks : (Σ v, Fin (n v + 1)) ≃ H.Dart) (ρ : Equiv.Perm H.Dart),
      (∀ v i, (marks ⟨v,i⟩).fst = v) ∧
      (∀ v, StrictMono (fun i => k (marks ⟨v,i⟩))) ∧
      (∀ v i, ρ (marks ⟨v,i⟩) = marks ⟨v,i+1⟩) ∧
      (∀ v, ρ.IsCycleOn {d | d.fst = v}) ∧
      ρ.cycleFactorsFinset.card + (Finset.univ.filter fun d => ρ d = d).card = Fintype.card W := by
-- BODY
  classical
  let D (v : W) := {d : H.Dart // d.fst = v}
  let (v : W) : LinearOrder (D v) := LinearOrder.lift' (fun d : D v => k d.val)
    (fun a b eq => Subtype.ext (distinct _ _ (a.prop.trans b.prop.symm) eq))
  let n (v : W) := Fintype.card (D v) - 1
  have size (v : W) : Fintype.card (D v) = n v + 1 := by
    obtain ⟨d, hd⟩ := inh v
    have := Fintype.card_pos_iff.mpr (⟨⟨d,hd⟩⟩ : Nonempty (D v))
    dsimp [n]; omega
  let enum (v : W) := Fintype.orderIsoFinOfCardEq (D v) (size v)
  let marks : (Σ v, Fin (n v+1)) ≃ H.Dart :=
    (Equiv.sigmaCongrRight fun v => (enum v).toEquiv).trans
      (Equiv.sigmaFiberEquiv (fun d : H.Dart => d.fst))
  let rot : Equiv.Perm (Σ v, Fin (n v+1)) := Equiv.sigmaCongrRight (fun v => finRotate (n v+1))
  let ρ : Equiv.Perm H.Dart := marks.symm.trans (rot.trans marks)
  have base (v i) : (marks ⟨v,i⟩).fst = v := (enum v i).prop
  have step (v i) : ρ (marks ⟨v,i⟩) = marks ⟨v,i+1⟩ := by
    simp [ρ, rot]
  have pow (v) (j : ℕ) : (ρ ^ j) (marks ⟨v,0⟩) = marks ⟨v, Fin.ofNat (n v+1) j⟩ := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', mul_apply, ih, step]
      exact congrArg (fun i => marks ⟨v,i⟩) (Fin.ext (Nat.add_mod j 1 (n v+1)).symm)
  have same (v i) : ρ.SameCycle (marks ⟨v,0⟩) (marks ⟨v,i⟩) :=
    ⟨(i.val : ℤ), by simpa using pow v i.val⟩
  have keep (d : H.Dart) : (ρ d).fst = d.fst := by
    obtain ⟨⟨v,i⟩,rfl⟩ := marks.surjective d
    rw [step, base, base]
  have cyclic (v) : ρ.IsCycleOn {d | d.fst = v} := by
    refine ⟨⟨fun d hd => (keep d).trans hd, ρ.injective.injOn, fun d hd => ?_⟩, ?_⟩
    · exact ⟨ρ.symm d, (keep _).symm.trans ((congrArg (fun e : H.Dart => e.fst)
        (ρ.apply_symm_apply d)).trans hd), ρ.apply_symm_apply d⟩
    · intro a ha b hb
      obtain ⟨⟨v₁,i⟩,rfl⟩ := marks.surjective a
      obtain ⟨⟨v₂,j⟩,rfl⟩ := marks.surjective b
      obtain rfl : v₁ = v := (base _ _).symm.trans ha
      obtain rfl : v₂ = v₁ := (base _ _).symm.trans hb
      exact (same _ i).symm.trans (same _ j)
  refine ⟨n, marks, ρ, base, fun v => (enum v).strictMono, step, cyclic, ?_⟩
  let fixed := Finset.univ.filter fun d => ρ d = d
  let allC := ρ.cycleFactorsFinset.disjSum fixed
  let code (d : H.Dart) : Equiv.Perm H.Dart ⊕ H.Dart :=
    if ρ d = d then .inr d else .inl (ρ.cycleOf d)
  have mem (d : H.Dart) : code d ∈ allC := by
    by_cases h : ρ d = d <;> simp [allC, code, fixed, h, cycleOf_mem_cycleFactorsFinset_iff,
      mem_support]
  have eqCode {a b : H.Dart} : code a = code b ↔ ρ.SameCycle a b := by
    by_cases ha : ρ a = a
    · constructor
      · intro h
        by_cases hb : ρ b = b <;> simp [code, ha, hb] at h
        exact h.sameCycle _
      · intro h
        rw [h.eq_of_left ha]
    · by_cases hb : ρ b = b
      · have ns : ¬ρ.SameCycle a b := fun h => ha (h.eq_of_right hb ▸ hb)
        simp [code, ha, hb, ns]
      · simp [code, ha, hb, sameCycle_iff_cycleOf_eq_of_mem_support
          (mem_support.mpr ha) (mem_support.mpr hb)]
  let rep (v : W) : allC := ⟨code (marks ⟨v,0⟩), mem _⟩
  have inj : Function.Injective rep := by
    intro a b h
    obtain ⟨j, _, _, eq⟩ := (eqCode.mp (congrArg Subtype.val h)).exists_pow_eq ρ
    rw [pow] at eq
    exact congrArg Sigma.fst (marks.injective eq)
  have surj : Function.Surjective rep := by
    rintro ⟨g,hg⟩
    have hit : ∃ d, code d = g := by
      cases g with
      | inl f =>
        have hf := Finset.inl_mem_disjSum.mp hg
        obtain ⟨d,hd⟩ := (mem_cycleFactorsFinset_iff.mp hf).1.nonempty_support
        have hρ := mem_support.mp (mem_cycleFactorsFinset_support_le hf hd)
        exact ⟨d, by simp [code, hρ, ← cycle_is_cycleOf hd hf]⟩
      | inr d =>
        have hρ := (Finset.mem_filter.mp (Finset.inr_mem_disjSum.mp hg)).2
        exact ⟨d, by simp [code, hρ]⟩
    obtain ⟨d,hd⟩ := hit
    obtain ⟨⟨v,i⟩,rfl⟩ := marks.surjective d
    exact ⟨v, Subtype.ext ((eqCode.mpr (same v i)).trans hd)⟩
  simpa [allC, fixed] using (Fintype.card_congr (Equiv.ofBijective rep ⟨inj,surj⟩)).symm
