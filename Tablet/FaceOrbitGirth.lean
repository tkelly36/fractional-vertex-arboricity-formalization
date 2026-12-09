import Tablet.NonbacktrackingWalkGirth
import Mathlib.GroupTheory.Perm.Cycle.Factors

-- [TABLET NODE: FaceOrbitGirth]
theorem FaceOrbitGirth {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hd : ∀ v, 2 ≤ G.degree v)
    (ρ σ : Equiv.Perm G.Dart) (hr : ∀ v, ρ.IsCycleOn {d | d.fst = v})
    (hs : ∀ d, σ d = ρ d.symm)
    {c : Equiv.Perm G.Dart} (hc : c ∈ σ.cycleFactorsFinset) :
    G.egirth ≤ c.support.card := by
-- BODY
  have join (d : G.Dart) : (σ d).fst = d.snd := by
    rw [hs]
    exact (hr d.snd).1.mapsTo (x := d.symm) rfl
  have forward (d : G.Dart) : (σ d).snd ≠ d.fst := by
    have hn := hd d.snd
    rw [← G.dart_fst_fiber_card_eq_degree] at hn
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hn
    have hset : ({e : G.Dart | e.fst = d.snd} : Set G.Dart).Nontrivial :=
      ⟨a, (Finset.mem_filter.mp ha).2, b, (Finset.mem_filter.mp hb).2, hab⟩
    intro he
    apply (hr d.snd).apply_ne hset (a := d.symm) rfl
    rw [← hs]
    exact SimpleGraph.Dart.ext _ _ (Prod.ext (join d) he)
  obtain ⟨x, hx⟩ := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1.nonempty_support
  let D (i : ℕ) : G.Dart := (σ ^ i) x
  have step (i : ℕ) : D (i+1) = σ (D i) := by simp [D, pow_succ', Equiv.Perm.mul_apply]
  have adj (i : ℕ) : G.Adj (D i).fst (D (i+1)).fst := by rw [step, join]; exact (D i).adj
  have trace (n : ℕ) : ∀ k, ∃ w : G.Walk (D k).fst (D (k+n)).fst,
      w.length = n ∧ ∀ j ≤ n, w.getVert j = (D (k+j)).fst := by
    induction n with
    | zero =>
      intro k
      exact ⟨.nil, rfl, fun j hj => by simp [Nat.eq_zero_of_le_zero hj]⟩
    | succ n ih =>
      intro k
      obtain ⟨p, hp, hv⟩ := ih (k+1)
      have eqn : k+1+n = k+(n+1) := by omega
      refine ⟨(p.cons (adj k)).copy rfl (congrArg (fun i => (D i).fst) eqn), ?_, ?_⟩
      · simp [hp]
      · intro j hj
        cases j with
        | zero => simp
        | succ j =>
          simp only [SimpleGraph.Walk.getVert_copy, SimpleGraph.Walk.getVert_cons_succ]
          rw [hv j (by omega), show k + 1 + j = k + (j+1) by omega]
  let n := c.support.card
  obtain ⟨w, hw, hv⟩ := trace n 0
  have hret : D (0+n) = D 0 := by
    simpa [D, n] using (Equiv.Perm.isCycleOn_support_of_mem_cycleFactorsFinset hc).pow_card_apply hx
  let loop := w.copy rfl (congrArg (fun d : G.Dart => d.fst) hret)
  have hl : loop.length = n := by simp [loop, hw]
  have hvl (j : ℕ) (hj : j ≤ n) : loop.getVert j = (D j).fst := by simpa [loop] using hv j hj
  have hpos : 0 < n := Finset.card_pos.mpr ⟨x, hx⟩
  rw [← show loop.length = c.support.card from hl]
  apply NonbacktrackingWalkGirth loop (hl ▸ hpos)
  intro i hi
  rw [hl] at hi
  rw [hvl _ (by omega), hvl _ hi, step (i+1), join, step i]
  exact (forward (D i)).symm
