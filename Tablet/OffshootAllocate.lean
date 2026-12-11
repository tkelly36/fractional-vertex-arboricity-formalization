import Tablet.OffshootMask
import Tablet.PacketTrim

open scoped BigOperators

-- [TABLET NODE: OffshootAllocate]
theorem OffshootAllocate {V : Type*} [Finite V] {G : SimpleGraph V}
    {n : ℕ} {k : ℚ} (S : Set V) (w : Fin n → ℚ)
    (W L O : Fin n → Set V) (d : Fin n → V → ℚ)
    (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = k)
    (hW : ∀ i, W i ⊆ Sᶜ)
    (hL : ∀ i, L i ⊆ S) (hO : ∀ i, O i ⊆ L i)
    (hd : ∀ i v, 0 ≤ d i v)
    (hold : ∀ v ∉ S, PacketMass w {i | v ∈ W i} = 1)
    (hlocal : ∀ i, ∃ t : ℕ, 0 < t ∧ ∃ A : Fin t → Set V,
      (∀ j, OffshootMask G (L i) (O i) (A j)) ∧
      ∀ v, d i v ≤ PacketMass (fun _ : Fin t => (1 : ℚ) / t) {j | v ∈ A j})
    (hcover : ∀ v ∈ S, 1 ≤ ∑ i, w i * d i v)
    (hglue : ∀ i A, OffshootMask G (L i) (O i) A → (G.induce (W i ∪ A)).IsAcyclic) :
    Nonempty (ForestPackets G k Set.univ) := by
-- BODY
  classical
  have _hO := hO
  have _hd := hd
  choose t htpos A hmask hdem using hlocal
  let I := Σ i : Fin n, Fin (t i)
  let e := Fintype.equivFin I
  let z (i : Fin n) := w i * ((1 : ℚ) / t i)
  let B (i : Fin n) (j : Fin (t i)) := W i ∪ A i j
  let z' (j : Fin (Fintype.card I)) := z (e.symm j).1
  let B' (j : Fin (Fintype.card I)) := B (e.symm j).1 (e.symm j).2
  have grouped (g : I → ℚ) :
      ∑ j, g (e.symm j) = ∑ i, ∑ j : Fin (t i), g ⟨i, j⟩ := by
    rw [← Fintype.sum_sigma']
    exact Fintype.sum_equiv e.symm _ _ fun _ => rfl
  have hz (i : Fin n) : 0 ≤ z i := by
    exact mul_nonneg (hw i) (by positivity)
  have hzt (i : Fin n) : ∑ _ : Fin (t i), z i = w i := by
    have hne : (t i : ℚ) ≠ 0 := by exact_mod_cast (htpos i).ne'
    simp [z, nsmul_eq_mul, div_eq_mul_inv, mul_left_comm, hne]
  have hA (i : Fin n) (j : Fin (t i)) : A i j ⊆ S :=
    (hmask i j).1.trans (hL i)
  have hm (v : V) : PacketMass z' {j | v ∈ B' j} =
      ∑ i, ∑ j, if v ∈ B i j then z i else 0 := by
    refine Eq.trans ?_ (grouped (fun x => if v ∈ B x.1 x.2 then z x.1 else 0))
    unfold PacketMass
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : v ∈ B (e.symm j).1 (e.symm j).2 <;> simp [B', z', hj]
  have hcover' (v : V) (_ : v ∈ (Set.univ : Set V)) :
      1 ≤ PacketMass z' {j | v ∈ B' j} := by
    rw [hm]
    by_cases hv : v ∈ S
    · refine (hcover v hv).trans (Finset.sum_le_sum fun i _ => ?_)
      have hnot : v ∉ W i := fun h => (hW i h) hv
      calc
        w i * d i v ≤ w i * PacketMass (fun _ : Fin (t i) => (1 : ℚ) / t i)
            {j | v ∈ A i j} := mul_le_mul_of_nonneg_left (hdem i v) (hw i)
        _ = ∑ j, if v ∈ B i j then z i else 0 := by
          simp only [PacketMass, Set.mem_ofPred_eq, Finset.mul_sum, B, Set.mem_union,
            hnot, false_or, z]
          apply Finset.sum_congr rfl
          intro j _
          split <;> simp
    · have ext (i : Fin n) :
          ∑ j, (if v ∈ B i j then z i else 0) = if v ∈ W i then w i else 0 := by
        have hnot (j) : v ∉ A i j := fun h => hv (hA i j h)
        simp only [B, Set.mem_union, hnot, or_false]
        by_cases h : v ∈ W i <;> simp [h, hzt]
      simp_rw [ext]
      change 1 ≤ PacketMass w {i | v ∈ W i}
      rw [hold v hv]
  have ht' : ∑ j, z' j = k := by
    change ∑ j, z (e.symm j).1 = k
    rw [grouped (fun x => z x.1)]
    simpa only [hzt] using ht
  obtain ⟨p, _, _, _, _⟩ :=
    PacketTrim z' B' (fun j => hz (e.symm j).1) ht' (fun _ => Set.subset_univ _)
      (fun j => hglue _ _ (hmask (e.symm j).1 (e.symm j).2)) hcover'
  exact ⟨p⟩
