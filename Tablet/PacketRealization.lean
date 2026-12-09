import Tablet.ForestPackets
import Tablet.FractionalArborization

-- [TABLET NODE: PacketRealization]
theorem PacketRealization {V : Type*} {G : SimpleGraph V} {k : ℚ}
    (p : ForestPackets G k Set.univ) : FractionalArborization G (k : ℝ) := by
-- BODY
  classical
  let w (i : Fin p.n) : ℝ := p.weight i
  have hw (i) : 0 ≤ w i := by
    dsimp only [w]
    exact_mod_cast p.nonneg i
  have htotal : ∑ i, w i = (k : ℝ) := by
    dsimp only [w]
    exact_mod_cast p.total
  let prior (i : Fin p.n) := Finset.univ.filter (· < i)
  let s (i) := ∑ j ∈ prior i, w j
  let J (i) := Set.Ioo (s i) (s i + w i)
  have hleft (i) : 0 ≤ s i := Finset.sum_nonneg fun j _ => hw j
  have hbound (i) (t : Finset (Fin p.n)) (ht : insert i (prior i) ⊆ t) :
      s i + w i ≤ ∑ j ∈ t, w j := by
    have hi : i ∉ prior i := by simp [prior]
    calc
      s i + w i = ∑ j ∈ insert i (prior i), w j := by
        rw [Finset.sum_insert hi, add_comm]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg ht (fun j _ _ => hw j)
  have hright (i) : s i + w i ≤ (k : ℝ) :=
    htotal ▸ hbound i Finset.univ (Finset.subset_univ _)
  have hsep {i j : Fin p.n} (hij : i < j) : s i + w i ≤ s j := by
    apply hbound
    apply Finset.insert_subset
    · simpa [prior] using hij
    · intro l hl
      have hli : l < i := (Finset.mem_filter.mp hl).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hli.trans hij⟩
  have hordered {i j : Fin p.n} (hij : i < j) : Disjoint (J i) (J j) :=
    Set.disjoint_left.mpr fun _ hi hj => (hi.2.trans_le (hsep hij)).not_ge hj.1.le
  have hd {i j : Fin p.n} (hij : i ≠ j) : Disjoint (J i) (J j) := by
    rcases lt_or_gt_of_ne hij with h | h
    · exact hordered h
    · exact (hordered h).symm
  have hm (i) : MeasurableSet (J i) := measurableSet_Ioo
  have hvol (i) : MeasureTheory.volume (J i) = ENNReal.ofReal (w i) := by
    simp [J, Real.volume_Ioo]
  let indices (v : V) := Finset.univ.filter fun i => v ∈ p.active i
  let φ (v : V) := ⋃ i ∈ indices v, J i
  have hmem {a v} : a ∈ φ v ↔ ∃ i, v ∈ p.active i ∧ a ∈ J i := by
    simp [φ, indices]
  refine ⟨φ, ?_, ?_⟩
  · intro v
    refine ⟨((indices v).measurableSet_biUnion (fun i _ => hm i)).nullMeasurableSet, ?_, ?_⟩
    · have hmass : ∑ i ∈ indices v, p.weight i = 1 := by
        simpa [indices, Finset.sum_filter, PacketMass] using p.marginal v (Set.mem_univ v)
      have hsum : ∑ i ∈ indices v, w i = 1 := by
        dsimp only [w]
        exact_mod_cast hmass
      calc
        MeasureTheory.volume (φ v) = ∑ i ∈ indices v, MeasureTheory.volume (J i) :=
          MeasureTheory.measure_biUnion_finset (fun _ _ _ _ hij => hd hij) (fun i _ => hm i)
        _ = ∑ i ∈ indices v, ENNReal.ofReal (w i) := Finset.sum_congr rfl fun i _ => hvol i
        _ = ENNReal.ofReal (∑ i ∈ indices v, w i) :=
          (ENNReal.ofReal_sum_of_nonneg (fun i _ => hw i)).symm
        _ = 1 := by rw [hsum, ENNReal.ofReal_one]
    · intro a ha
      obtain ⟨i, _, hi⟩ := hmem.mp ha
      exact ⟨(hleft i).trans_lt hi.1, hi.2.trans_le (hright i)⟩
  · intro a
    by_cases ha : ∃ i, a ∈ J i
    · obtain ⟨i, hi⟩ := ha
      have hfiber : {v | a ∈ φ v} = p.active i := by
        ext v
        constructor
        · intro hv
          obtain ⟨j, hjv, hj⟩ := hmem.mp hv
          have hji : j = i := by
            by_contra h
            exact Set.disjoint_left.mp (hd h) hj hi
          exact hji ▸ hjv
        · exact fun hv => hmem.mpr ⟨i, hv, hi⟩
      rw [hfiber]
      exact p.forest i
    · have hempty : {v | a ∈ φ v} = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro v hv
        obtain ⟨i, _, hi⟩ := hmem.mp hv
        exact ha ⟨i, hi⟩
      rw [hempty]
      exact SimpleGraph.IsAcyclic.of_subsingleton
