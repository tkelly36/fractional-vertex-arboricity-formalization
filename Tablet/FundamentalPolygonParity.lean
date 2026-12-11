import Tablet.PolygonalRayCrossingParity
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.GroupTheory.Perm.Fin

open Set Filter Equiv.Perm
open scoped Topology

-- [TABLET NODE: FundamentalPolygonParity]
theorem FundamentalPolygonParity {W : Type*} (H T : SimpleGraph W) (sub : T ≤ H)
    (conn : T.Connected) (q : W ↪ ℝ × ℝ)
    (generic : ∀ v w, v ≠ w → |(q v).1 - (q w).1| ≠ |(q v).2 - (q w).2|)
    (proper : ∀ v w i j, H.Adj v w → H.Adj i j → s(v,w) ≠ s(i,j) →
      ∀ z ∈ segment ℝ (q v) (q w) ∩ segment ℝ (q i) (q j),
        (z = q v ∨ z = q w) ∧ (z = q i ∨ z = q j))
    (d : H.Dart) (missing : ¬T.Adj d.fst d.snd) :
    ∃ χ : ℝ × ℝ → ZMod 2,
      (∀ z, z ∉ segment ℝ (q d.fst) (q d.snd) →
        (∀ v w, T.Adj v w → z ∉ segment ℝ (q v) (q w)) →
        ∀ᶠ y in 𝓝 z, χ y = χ z) ∧
      ∀ z ∈ segment ℝ (q d.fst) (q d.snd),
        (∀ v, z.1 + z.2 ≠ (q v).1 + (q v).2) →
        ∀ᶠ t in 𝓝[>] (0 : ℝ), χ (z.1-t,z.2+t) ≠ χ (z.1+t,z.2-t) := by
-- BODY
  classical
  obtain ⟨p, hp⟩ := conn.exists_isPath d.snd d.fst
  have long : 2 ≤ p.length := by
    by_contra! h
    rcases (by omega : p.length = 0 ∨ p.length = 1) with hz | ho
    · exact d.adj.ne (SimpleGraph.Walk.exists_length_eq_zero_iff.mp ⟨p,hz⟩).symm
    · exact missing (SimpleGraph.Walk.adj_of_length_eq_one ho).symm
  let n := p.length+1
  let v (i : Fin n) := p.getVert i.val
  have vi : Function.Injective v := fun i j h => Fin.ext
    (hp.getVert_injOn (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt) h)
  let r := finRotate n
  let k := Fin.last p.length
  have last : v k = d.fst := p.getVert_length
  have first : v (r k) = d.snd := by simp [v,r,k,n]
  have next (i : Fin n) (hi : i ≠ k) : T.Adj (v i) (v (r i)) := by
    have lt : i.val < p.length := Fin.lt_last_iff_ne_last.mpr hi
    have val : (r i).val = i.val+1 := coe_finRotate_of_ne_last hi
    simpa only [v,val] using p.adj_getVert_succ lt
  have adj (i) : H.Adj (v i) (v (r i)) := by
    by_cases hi : i = k
    · simpa [hi,last,first] using d.adj
    · exact sub (next i hi)
  have sides {i j : Fin n} (ne : i ≠ j) : s(v i,v (r i)) ≠ s(v j,v (r j)) := by
    intro h
    rcases Sym2.eq_iff.mp h with ⟨h,_⟩ | ⟨a,b⟩
    · exact ne (vi h)
    · have h := congrArg Fin.val (vi a)
      have h' := congrArg Fin.val (vi b)
      have il := i.isLt
      have jl := j.isLt
      simp only [r, n, coe_finRotate] at h h'
      dsimp only [n] at il jl
      by_cases hi : i = Fin.last p.length <;> by_cases hj : j = Fin.last p.length
      all_goals simp only [hi,hj,if_true,if_false,Fin.val_last] at h h'
      all_goals omega
  let A : (ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ := (LinearMap.fst ℝ ℝ ℝ).prod
    (LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ)
  have ai : Function.Injective A := by
    intro a b h
    have x := congrArg Prod.fst h
    change a.1 = b.1 at x
    have y : a.1+a.2 = b.1+b.2 := congrArg Prod.snd h
    exact Prod.ext x (by linarith)
  let P (i) := A (q (v i))
  let ht (i) := (P i).2
  have hh : Function.Injective ht := by
    intro i j eq
    by_contra ne
    have bad := generic _ _ (vi.ne ne)
    change (q (v i)).1 + (q (v i)).2 = (q (v j)).1 + (q (v j)).2 at eq
    exact bad (by rw [show (q (v i)).1 - (q (v j)).1 = -((q (v i)).2 - (q (v j)).2)
      by linarith, abs_neg])
  let x (i) := (P i).1
  let slope (i) := (x (r i) - x i) / (ht (r i) - ht i)
  let X (i) : ℝ →ᵃ[ℝ] ℝ := AffineMap.const ℝ ℝ (x i) +
    slope i • (AffineMap.id ℝ ℝ - AffineMap.const ℝ ℝ (ht i))
  have left (i) : X i (ht i) = x i := by
    change x i + slope i * (ht i - ht i) = _
    ring
  have right (i) : X i (ht (r i)) = x (r i) := by
    have ne : ht (r i) - ht i ≠ 0 := sub_ne_zero.mpr fun eq =>
      (adj i).ne (congrArg v (hh eq)).symm
    change x i + ((x (r i) - x i) / _) * (ht (r i) - ht i) = _
    rw [div_mul_cancel₀ _ ne]
    ring
  let g (i) := (X i).prod (AffineMap.id ℝ ℝ)
  have mem (i) (z : ℝ × ℝ) :
      (z.2 ∈ uIcc (ht i) (ht (r i)) ∧ z.1 = X i z.2) ↔
      z ∈ A '' segment ℝ (q (v i)) (q (v (r i))) := by
    have imageA : A '' segment ℝ (q (v i)) (q (v (r i))) = segment ℝ (P i) (P (r i)) :=
      image_segment ℝ A.toAffineMap _ _
    rw [imageA]
    have img := image_segment ℝ (g i) (ht i) (ht (r i))
    have a : g i (ht i) = P i := Prod.ext (left i) rfl
    have b : g i (ht (r i)) = P (r i) := Prod.ext (right i) rfl
    rw [a,b,segment_eq_uIcc] at img
    change _ ↔ z ∈ segment ℝ (P i) (P (r i))
    rw [← img]
    constructor
    · rintro ⟨hy,hx⟩
      exact ⟨z.2, hy, Prod.ext hx.symm rfl⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨hy,rfl⟩
  have hn : 3 ≤ n := Nat.succ_le_succ long
  have cyc := (isCycle_finRotate_of_le (by omega : 2 ≤ n)).isCycleOn
  have moves : ∀ i, r i ≠ i := fun i h => (adj i).ne (congrArg v h).symm
  have univ : {i | (finRotate n) i ≠ i} = univ := Set.eq_univ_of_forall moves
  rw [univ] at cyc
  obtain ⟨χ,loc,cross⟩ := PolygonalRayCrossingParity hn r cyc ht hh X
    (fun i => (right i).trans (left (r i)).symm) (by
      intro i j ne z hi hj
      obtain ⟨a, ha, rfl⟩ := (mem i z).mp hi
      obtain ⟨b, hb, eq⟩ := (mem j _).mp hj
      obtain rfl := ai eq
      exact ((proper _ _ _ _ (adj i) (adj j) (sides ne) _ ⟨ha,hb⟩).1).imp
        (congrArg (fun z => (A z).2)) (congrArg (fun z => (A z).2)))
  refine ⟨χ ∘ A, ?_, ?_⟩
  · intro z hd hT
    apply A.continuous_of_finiteDimensional.continuousAt.eventually (p := fun y => χ y = χ (A z))
    apply loc
    intro i hi
    obtain hh := ai.mem_set_image.mp ((mem i _).mp hi)
    by_cases eq : i = k
    · exact hd (by simpa only [eq,last,first] using hh)
    · exact hT _ _ (next i eq) hh
  · intro z hz regular
    have hz' := (mem k (A z)).mpr ⟨z, by simpa only [last,first] using hz, rfl⟩
    filter_upwards [cross k _ hz' (fun j => regular (v j))] with t ht'
    intro eq
    apply ht'
    change χ (A (z.1-t,z.2+t)) = χ (A (z.1+t,z.2-t)) at eq
    have form (a : ℝ × ℝ) : A a = (a.1,a.1+a.2) := rfl
    simpa only [form,sub_add_add_cancel,add_add_sub_cancel] using eq
