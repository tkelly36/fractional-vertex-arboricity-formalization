import Tablet.Preamble
import Mathlib.GroupTheory.Perm.Cycle.Factors

open Equiv.Perm

-- [TABLET NODE: OrientedContourDartCycles]
theorem OrientedContourDartCycles {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (ρ : Equiv.Perm G.Dart)
    (atVertex : ∀ d, (ρ d).fst = d.fst)
    {m : ℕ} (l : Fin m → ℕ) (trace : (Σ c, Fin (l c + 1)) ≃ G.Dart)
    (step : ∀ c i, trace ⟨c, i+1⟩ = ρ (trace ⟨c,i⟩).symm) :
    ∃ σ : Equiv.Perm G.Dart, (∀ d, σ d = ρ d.symm) ∧ σ.cycleFactorsFinset.card = m := by
-- BODY
  classical
  let rev : Equiv.Perm G.Dart := ⟨SimpleGraph.Dart.symm, SimpleGraph.Dart.symm,
    SimpleGraph.Dart.symm_symm, SimpleGraph.Dart.symm_symm⟩
  let σ : Equiv.Perm G.Dart := rev.trans ρ
  have noFix (d : G.Dart) : σ d ≠ d := by
    intro h
    exact d.adj.ne ((congrArg (fun z : G.Dart => z.fst) h).symm.trans (atVertex d.symm))
  have powers (c : Fin m) (k : ℕ) :
      (σ ^ k) (trace ⟨c, 0⟩) = trace ⟨c, Fin.ofNat (l c + 1) k⟩ := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_apply, ih]
      exact (step ..).symm.trans (congrArg (fun i => trace ⟨c,i⟩)
        (Fin.ext (Nat.add_mod k 1 (l c + 1)).symm))
  let factor (c : Fin m) : σ.cycleFactorsFinset := ⟨σ.cycleOf (trace ⟨c,0⟩),
    cycleOf_mem_cycleFactorsFinset_iff.mpr (mem_support.mpr (noFix _))⟩
  have inject : Function.Injective factor := by
    intro c d eqf
    have eqc := (sameCycle_iff_cycleOf_eq_of_mem_support
      (mem_support.mpr (noFix (trace ⟨c,0⟩))) (mem_support.mpr (noFix (trace ⟨d,0⟩)))).mpr
      (congrArg Subtype.val eqf)
    obtain ⟨k, _, _, hk⟩ := eqc.exists_pow_eq σ
    rw [powers] at hk
    exact congrArg Sigma.fst (trace.injective hk)
  have surject : Function.Surjective factor := by
    rintro ⟨g, hg⟩
    obtain ⟨z, hz⟩ := (mem_cycleFactorsFinset_iff.mp hg).1.nonempty_support
    obtain ⟨⟨c,i⟩, rfl⟩ := trace.surjective z
    refine ⟨c, Subtype.ext ?_⟩
    have same : σ.SameCycle (trace ⟨c,0⟩) (trace ⟨c,i⟩) :=
      ⟨(i.val : ℤ), by simpa using powers c i.val⟩
    exact same.cycleOf_eq.trans (cycle_is_cycleOf hz hg).symm
  refine ⟨σ, fun _ => rfl, ?_⟩
  simpa using (Fintype.card_congr (Equiv.ofBijective factor ⟨inject, surject⟩)).symm
