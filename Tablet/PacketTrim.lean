import Tablet.ForestPackets

open scoped BigOperators

-- [TABLET NODE: PacketTrim]
theorem PacketTrim {V : Type*} [Finite V] {G : SimpleGraph V} {k : ℚ}
    {S : Set V} {n : ℕ} (w : Fin n → ℚ) (A : Fin n → Set V)
    (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = k)
    (hS : ∀ i, A i ⊆ S) (hf : ∀ i, (G.induce (A i)).IsAcyclic)
    (hc : ∀ v ∈ S, 1 ≤ PacketMass w {i | v ∈ A i}) :
    ∃ (p : ForestPackets G k S) (parent : Fin p.n → Fin n),
      (∀ i, PacketMass p.weight {j | parent j = i} = w i) ∧
      (∀ j, p.active j ⊆ A (parent j)) ∧
      (∀ v ∈ S, PacketMass w {i | v ∈ A i} = 1 →
        ∀ j, v ∈ p.active j ↔ v ∈ A (parent j)) := by
-- BODY
  classical
  let _ := Fintype.ofFinite V
  -- Take the remaining quota from the first weight before recursing on the tail.
  have quota (m : ℕ) (a : Fin m → ℚ) (ha : ∀ i, 0 ≤ a i) (q : ℚ)
      (hq : 0 ≤ q) (hle : q ≤ ∑ i, a i) :
      ∃ b : Fin m → ℚ, (∀ i, 0 ≤ b i ∧ b i ≤ a i) ∧ ∑ i, b i = q := by
    induction m generalizing q with
    | zero =>
      exact ⟨a, fun i => Fin.elim0 i, by
        simpa using le_antisymm hq (show q ≤ 0 by simpa using hle)⟩
    | succ m ih =>
      rw [Fin.sum_univ_succ] at hle
      let r := min q (a 0)
      have hr₀ : 0 ≤ r := le_min hq (ha 0)
      have hrq : r ≤ q := min_le_left ..
      have hra : r ≤ a 0 := min_le_right ..
      have htail : q - r ≤ ∑ i : Fin m, a i.succ := by
        rcases le_total q (a 0) with h | h
        · simpa [r, min_eq_left h] using Finset.sum_nonneg (fun i _ => ha i.succ)
        · exact sub_le_iff_le_add.mpr (by simpa [r, min_eq_right h, add_comm] using hle)
      obtain ⟨b, hb, hbq⟩ := ih (fun i => a i.succ) (fun i => ha i.succ) (q - r)
        (sub_nonneg.mpr hrq) htail
      refine ⟨Fin.cons r b, ?_, ?_⟩
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa using And.intro hr₀ hra
        · simpa using hb j
      · rw [Fin.sum_univ_succ]
        simp [hbq]
  let original (v : V) := PacketMass w {i | v ∈ A i}
  -- Index the working palette independently of its original parent indices.
  have trim (T : Finset V) (hT : ∀ v ∈ T, v ∈ S) :
      ∃ (m : ℕ) (z : Fin m → ℚ) (B : Fin m → Set V) (f : Fin m → Fin n),
        (∀ i, 0 ≤ z i) ∧ (∑ i, z i = k) ∧
        (∀ i, PacketMass z {j | f j = i} = w i) ∧
        (∀ j, B j ⊆ A (f j)) ∧
        (∀ v ∈ S, PacketMass z {j | v ∈ B j} = if v ∈ T then 1 else original v) ∧
        (∀ v ∈ S, original v = 1 → ∀ j, v ∈ B j ↔ v ∈ A (f j)) := by
    induction T using Finset.induction_on with
    | empty =>
      refine ⟨n, w, A, id, hw, ht, ?_, fun _ => Set.Subset.rfl, ?_, ?_⟩
      · intro i
        simp [PacketMass]
      · simp [original]
      · simp
    | @insert v T hv ih =>
      have hvS := hT v (Finset.mem_insert_self v T)
      obtain ⟨m, z, B, f, hz, htotal, hparent, hsub, hm, hexact⟩ :=
        ih (fun u hu => hT u (Finset.mem_insert_of_mem hu))
      by_cases he : original v = 1
      · refine ⟨m, z, B, f, hz, htotal, hparent, hsub, ?_, hexact⟩
        intro u hu
        rw [hm u hu]
        by_cases huv : u = v
        · subst u
          simp [he, hv]
        · simp [huv]
      let a (i : Fin m) := if v ∈ B i then z i else 0
      have ha (i) : 0 ≤ a i := by
        dsimp [a]
        split <;> simp [hz]
      have hle : 1 ≤ ∑ i, a i := by
        change 1 ≤ PacketMass z {i | v ∈ B i}
        simpa [hm v hvS, hv, original] using hc v hvS
      obtain ⟨b, hb, hbs⟩ := quota m a ha 1 (by norm_num) hle
      have hbz (i) : b i ≤ z i := (hb i).2.trans (by
        dsimp [a]
        split <;> simp [hz])
      have hb₀ (i) (hi : v ∉ B i) : b i = 0 :=
        le_antisymm (by simpa [a, hi] using (hb i).2) (hb i).1
      let z' := Fin.append b (fun i => z i - b i)
      let B' := Fin.append B (fun i => B i \ {v})
      let f' := Fin.append f f
      have pairs (g : Fin (m + m) → ℚ) :
          ∑ j, g j = ∑ i : Fin m, (g (Fin.castAdd m i) + g (Fin.natAdd m i)) := by
        rw [Fin.sum_univ_add, Finset.sum_add_distrib]
      refine ⟨m + m, z', B', f', ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro j
        refine Fin.addCases (fun i => ?_) (fun i => ?_) j
        · simpa [z'] using (hb i).1
        · simpa only [z', Fin.append_right] using sub_nonneg.mpr (hbz i)
      · rw [pairs]
        simpa [-Fin.natAdd_eq_addNat, z', Fin.append_left, Fin.append_right] using htotal
      · intro i
        rw [PacketMass, pairs]
        apply Eq.trans _ (hparent i)
        unfold PacketMass
        apply Finset.sum_congr rfl
        intro j _
        simp only [z', f', Set.mem_ofPred_eq, Fin.append_left, Fin.append_right]
        by_cases hj : f j = i <;> simp [hj]
      · intro j
        refine Fin.addCases (fun i => ?_) (fun i => ?_) j
        · simpa [B', f', Fin.append_left] using hsub i
        · simpa only [B', f', Fin.append_right] using
            (show B i \ {v} ⊆ A (f i) from Set.sdiff_subset.trans (hsub i))
      · intro u hu
        by_cases huv : u = v
        · subst u
          simp only [Finset.mem_insert_self, if_true]
          rw [PacketMass, pairs, ← hbs]
          apply Finset.sum_congr rfl
          intro j _
          by_cases hj : v ∈ B j
          · simp [-Fin.natAdd_eq_addNat, B', z', Fin.append_left, Fin.append_right, hj]
          · simp [-Fin.natAdd_eq_addNat, B', z', Fin.append_left, Fin.append_right, hj, hb₀ j hj]
        · simp only [Finset.mem_insert, huv, false_or]
          rw [← hm u hu, PacketMass, pairs]
          unfold PacketMass
          apply Finset.sum_congr rfl
          intro j _
          by_cases hj : u ∈ B j <;>
            simp [-Fin.natAdd_eq_addNat, B', z', Fin.append_left, Fin.append_right, hj, huv]
      · intro u hu hu₁ j
        have huv : u ≠ v := fun h => he (h ▸ hu₁)
        refine Fin.addCases (fun i => ?_) (fun i => ?_) j
        · simpa [B', f', Fin.append_left] using hexact u hu hu₁ i
        · simpa [-Fin.natAdd_eq_addNat, B', f', Fin.append_right, huv] using hexact u hu hu₁ i
  let T := Finset.univ.filter fun v => v ∈ S
  have hT (v) : v ∈ T ↔ v ∈ S := by simp [T]
  obtain ⟨m, z, B, f, hz, htotal, hparent, hsub, hm, hexact⟩ :=
    trim T (fun v hv => (hT v).mp hv)
  let p : ForestPackets G k S :=
    { n := m
      weight := z
      active := B
      nonneg := hz
      total := htotal
      inside := fun i => (hsub i).trans (hS (f i))
      forest := fun i => (hf (f i)).embedding (G.induceHomOfLE (hsub i))
      marginal := fun v hv => by simpa [(hT v).mpr hv] using hm v hv }
  exact ⟨p, f, hparent, hsub, hexact⟩
