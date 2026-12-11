import Tablet.SubdivisionPiece
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators

open SimpleGraph

-- [TABLET NODE: RoutedSubdivisionGraph]
theorem RoutedSubdivisionGraph {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (R : PolygonalEdgeRouting G)
    (hc : G.Connected) (n : G.edgeSet → ℕ) :
    let W := V ⊕ (Σ e, Fin (n e + 1))
    ∃ (H : SimpleGraph W) (edge : (Σ e, Bool ⊕ Fin (n e)) ≃ H.edgeSet),
      (∀ s, (edge s).val = s((SubdivisionPiece R n s.1 s.2).1, (SubdivisionPiece R n s.1 s.2).2)) ∧
      H.Connected ∧ Nat.card W + Nat.card G.edgeSet = Nat.card V + Nat.card H.edgeSet ∧
      ∀ e, ∃ p : Fin (n e + 3) ↪ W, p 0 = .inl (R.orient e).fst ∧
        p (Fin.last _) = .inl (R.orient e).snd ∧
        (∀ k : Fin (n e + 1), p k.castSucc.succ = .inr ⟨e, k⟩) ∧
        ∀ i : Fin (n e + 2), H.Adj (p i.castSucc) (p i.succ) := by
-- BODY
  classical
  intro W
  let I := Σ e, Bool ⊕ Fin (n e)
  let piece (s : I) := SubdivisionPiece R n s.1 s.2
  let pair (s : I) : Sym2 W := s((piece s).1, (piece s).2)
  let H := fromEdgeSet (Set.range pair)
  have nodiag (s : I) : (piece s).1 ≠ (piece s).2 := by
    rcases s with ⟨e, b | i⟩
    · exact Sum.inl_ne_inr
    · intro h
      have h' : i.castSucc = i.succ := Sigma.mk.inj_iff.mp (Sum.inr.inj h) |>.2 |> eq_of_heq
      exact Fin.ne_of_val_ne (by simp) h'
  have adj (s : I) : H.Adj (piece s).1 (piece s).2 :=
    ⟨⟨s, rfl⟩, nodiag s⟩
  have inj : Function.Injective pair := by
    rintro ⟨e, s⟩ ⟨d, t⟩ h
    by_cases ed : e = d
    · subst d
      cases s with
      | inl b =>
        cases t with
        | inl c =>
          cases b <;> cases c <;> first | rfl | exfalso
          all_goals
            simp [W, pair, piece, SubdivisionPiece, (R.orient e).adj.ne,
              (R.orient e).adj.ne.symm] at h
        | inr j => simp [pair, piece, SubdivisionPiece] at h
      | inr i =>
        cases t with
        | inl c => simp [pair, piece, SubdivisionPiece] at h
        | inr j =>
          rcases Sym2.eq_iff.mp h with ⟨a, b⟩ | ⟨a, b⟩
          · have a' : i.castSucc = j.castSucc := eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj a)).2
            rw [Fin.castSucc_injective _ a']
          · have a' : i.castSucc = j.succ := eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj a)).2
            have b' : i.succ = j.castSucc := eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj b)).2
            have a'' : i.val = j.val + 1 := congrArg Fin.val a'
            have b'' : i.val + 1 = j.val := congrArg Fin.val b'
            omega
    · cases s <;> cases t <;>
        simp [W, pair, piece, SubdivisionPiece, ed] at h
  let edge : I ≃ H.edgeSet := Equiv.ofBijective (fun s => ⟨pair s, adj s⟩) ⟨
    fun _ _ h => inj (congrArg Subtype.val h), by
      rintro ⟨k, hk⟩
      have hm : k ∈ Set.range pair := (edgeSet_fromEdgeSet _ ▸ hk).1
      obtain ⟨s, rfl⟩ := hm
      exact ⟨s, rfl⟩⟩
  have paths (e : G.edgeSet) : ∃ p : Fin (n e + 3) ↪ W, p 0 = .inl (R.orient e).fst ∧
      p (Fin.last _) = .inl (R.orient e).snd ∧
      (∀ k : Fin (n e + 1), p k.castSucc.succ = .inr ⟨e, k⟩) ∧
      ∀ i : Fin (n e + 2), H.Adj (p i.castSucc) (p i.succ) := by
    let mid (k : Fin (n e+1)) : W := .inr ⟨e, k⟩
    let rest : Fin (n e+2) → W := Fin.snoc mid (.inl (R.orient e).snd)
    let p : Fin (n e+3) → W := Fin.cons (.inl (R.orient e).fst) rest
    have rm (k) : rest (Fin.castSucc k) = mid k := Fin.snoc_castSucc ..
    have rh : rest (Fin.last _) = .inl (R.orient e).snd := Fin.snoc_last ..
    have ps (k) : p (Fin.succ k) = rest k := Fin.cons_succ ..
    have hi : Function.Injective rest := Fin.snoc_injective_iff.mpr ⟨by
      intro i j h
      exact eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2, by simp [mid, Set.mem_range]⟩
    have pi : Function.Injective p := Fin.cons_injective_iff.mpr ⟨by
      rintro ⟨j, hj⟩
      induction j using Fin.lastCases with
      | last => exact (R.orient e).adj.ne (Sum.inl.inj (rh.symm.trans hj)).symm
      | cast k => exact Sum.inr_ne_inl ((rm k).symm.trans hj), hi⟩
    refine ⟨⟨p, pi⟩, rfl, (ps _).trans rh, fun k => (ps _).trans (rm k), ?_⟩
    change ∀ i : Fin (n e+2), H.Adj (p i.castSucc) (p i.succ)
    intro i
    induction i using Fin.cases with
    | zero =>
      change H.Adj (.inl (R.orient e).fst) (p (0 : Fin (n e+2)).succ)
      rw [ps, show (0 : Fin (n e+2)) = (0 : Fin (n e+1)).castSucc from rfl, rm]
      exact adj ⟨e, .inl false⟩
    | succ j =>
      change H.Adj (p j.castSucc.succ) (p j.succ.succ)
      rw [ps, ps, rm]
      induction j using Fin.lastCases with
      | last =>
        change H.Adj (mid (Fin.last _)) (rest (Fin.last _))
        rw [rh]
        exact (adj ⟨e, .inl true⟩).symm
      | cast k =>
        change H.Adj (mid k.castSucc) (rest k.succ.castSucc)
        rw [rm]
        exact adj ⟨e, .inr k⟩
  choose p pt ph pm pa using paths
  have reach (e) (k : Fin (n e+3)) : H.Reachable (.inl (R.orient e).fst) (p e k) := by
    induction k using Fin.induction with
    | zero => rw [pt]
    | succ k ih => exact ih.trans (pa e k).reachable
  have lift {v w} (h : G.Adj v w) : H.Reachable (.inl v) (.inl w) := by
    let e : G.edgeSet := ⟨s(v,w), h⟩
    have hr := reach e (Fin.last _)
    rw [ph] at hr
    rcases Sym2.eq_iff.mp (R.represents e) with ⟨a, b⟩ | ⟨a, b⟩
    · simpa [a, b] using hr
    · simpa [a, b] using hr.symm
  have old (v w : V) : H.Reachable (.inl v) (.inl w) := by
    obtain ⟨walk⟩ := hc.preconnected v w
    induction walk with
    | nil => exact Reachable.refl _
    | cons h _ ih => exact (lift h).trans ih
  refine ⟨H, edge, fun _ => rfl, (connected_iff_exists_forall_reachable _).mpr ?_, ?_,
    fun e => ⟨p e, pt e, ph e, pm e, pa e⟩⟩
  · obtain ⟨v⟩ := hc.nonempty
    refine ⟨.inl v, ?_⟩
    rintro (w | ⟨e, k⟩)
    · exact old v w
    · rw [← pm e k]
      exact (old v _).trans (reach _ _)
  · rw [← Nat.card_congr edge]
    simp [W, I, Nat.card_eq_fintype_card, Fintype.card_sigma, Finset.sum_add_distrib]
    omega
