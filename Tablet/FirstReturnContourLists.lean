import Tablet.Preamble
import Mathlib.GroupTheory.Perm.Cycle.Factors

open Equiv.Perm

-- [TABLET NODE: FirstReturnContourLists]
theorem FirstReturnContourLists {A D : Type*} [Fintype D] [DecidableEq D]
    (η : A ↪ D) (π : Equiv.Perm D) (σ : Equiv.Perm A)
    (moves : ∀ d, π d ≠ d)
    (hits : ∀ d, ∃ a, π.SameCycle d (η a))
    (first : ∀ a, ∃ t : ℕ, 0 < t ∧ (π ^ t) (η a) = η (σ a) ∧
      ∀ j, 0 < j → j < t → (π ^ j) (η a) ∉ Set.range η) :
    ∃ (l : Fin π.cycleFactorsFinset.card → ℕ) (trace : (Σ c, Fin (l c+1)) ≃ A),
      ∀ c i, trace ⟨c,i+1⟩ = σ (trace ⟨c,i⟩) := by
-- BODY
  classical
  let _ := Fintype.ofInjective η η.injective
  have next (a) : π.SameCycle (η a) (η (σ a)) := by
    obtain ⟨t,_,ht,_⟩ := first a
    exact ⟨(t : ℤ), by rwa [zpow_natCast]⟩
  have reflect (k : ℕ) (a b : A) (h : (π ^ k) (η a) = η b) : σ.SameCycle a b := by
    induction k using Nat.strong_induction_on generalizing a with
    | h k ih =>
      by_cases z : k = 0
      · subst k; change η a = η b at h
        rw [η.injective h]
      obtain ⟨t,ht,ret,skip⟩ := first a
      have le : t ≤ k := le_of_not_gt fun short => skip k (Nat.pos_of_ne_zero z) short ⟨b,h.symm⟩
      exact sameCycle_apply_left.mp (ih (k-t) (by omega) (σ a) (by
        rw [← ret,← mul_apply,← pow_add,Nat.sub_add_cancel le,h]))
  let C := π.cycleFactorsFinset
  let code (a : A) : C := ⟨π.cycleOf (η a),cycleOf_mem_cycleFactorsFinset_iff.mpr (mem_support.mpr (moves _))⟩
  have eqcode (a b) : code a = code b ↔ π.SameCycle (η a) (η b) :=
    Subtype.ext_iff.trans (sameCycle_iff_cycleOf_eq_of_mem_support
      (mem_support.mpr (moves _)) (mem_support.mpr (moves _))).symm
  have onto : Function.Surjective code := by
    rintro ⟨c,hc⟩
    obtain ⟨d,hd⟩ := (mem_cycleFactorsFinset_iff.mp hc).1.nonempty_support
    obtain ⟨a,ha⟩ := hits d
    exact ⟨a,Subtype.ext (((sameCycle_iff_cycleOf_eq_of_mem_support (mem_support.mpr (moves _))
      (mem_support.mpr (moves _))).mp ha.symm).trans (cycle_is_cycleOf hd hc).symm)⟩
  let row (c : C) := Finset.univ.filter fun a => code a = c
  have mem (c : C) (a : A) : a ∈ row c ↔ code a = c := by simp [row]
  have cyclic (c : C) : σ.IsCycleOn ↑(row c) := by
    have stays (a) : code (σ a) = code a := (eqcode ..).mpr (next a).symm
    refine ⟨⟨fun a ha => (mem ..).mpr ((stays a).trans ((mem ..).mp ha)),σ.injective.injOn,
      fun a ha => ⟨σ.symm a,?_,σ.apply_symm_apply _⟩⟩,?_⟩
    · apply (mem ..).mpr
      rw [← stays,σ.apply_symm_apply]; exact (mem ..).mp ha
    · intro a ha b hb
      obtain ⟨k,_,hk⟩ := ((eqcode ..).mp (((mem ..).mp ha).trans ((mem ..).mp hb).symm)).exists_pow_eq'
      exact reflect k a b hk
  choose base same using onto
  let idx := (Fintype.equivFinOfCardEq (Fintype.card_coe C)).symm
  let l (c : Fin C.card) := (row (idx c)).card-1
  have hb (c) := (mem (idx c) _).mpr (same (idx c))
  have len (c) : l c + 1 = (row (idx c)).card := by
    have := Finset.card_pos.mpr ⟨_,hb c⟩
    dsimp [l]; omega
  let f (s : Σ c, Fin (l c+1)) := (σ ^ s.2.val) (base (idx s.1))
  have rowf (s) : code (f s) = idx s.1 := (mem ..).mp
    ((cyclic _).1.mapsTo.perm_pow s.2.val (hb s.1))
  have fi : Function.Injective f := by
    rintro ⟨c,i⟩ ⟨k,j⟩ h
    obtain rfl : c = k := idx.injective (((rowf _).symm.trans (congrArg code h)).trans (rowf _))
    have eq := ((cyclic _).pow_apply_eq_pow_apply (hb c)).mp h
    have hi := i.isLt.trans_eq (len c)
    have hj := j.isLt.trans_eq (len c)
    change i.val % _ = j.val % (row (idx c)).card at eq
    exact congrArg (Sigma.mk c) (Fin.ext ((Nat.mod_eq_of_lt hi).symm.trans
      (eq.trans (Nat.mod_eq_of_lt hj))))
  have fs : Function.Surjective f := by
    intro a
    let c := idx.symm (code a)
    have memA : a ∈ row (idx c) := (mem ..).mpr (idx.apply_symm_apply _).symm
    obtain ⟨j,hj,eq⟩ := (cyclic _).exists_pow_eq (hb c) memA
    exact ⟨⟨c,j,by rwa [len]⟩,eq⟩
  refine ⟨l,Equiv.ofBijective f ⟨fi,fs⟩,?_⟩
  intro c i
  change (σ ^ (i+1).val) _ = σ ((σ ^ i.val) _)
  rw [← mul_apply,← pow_succ']
  apply ((cyclic _).pow_apply_eq_pow_apply (hb c)).mpr
  change (i+1).val % _ = (i.val+1) % _
  rw [← len,Fin.val_add_one]
  split_ifs with h
  · subst i; simp
  · simp
