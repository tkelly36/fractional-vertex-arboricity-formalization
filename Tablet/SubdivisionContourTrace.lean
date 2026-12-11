import Tablet.SubdivisionPiece
import Tablet.FirstReturnContourLists
import Mathlib.GroupTheory.Perm.Cycle.Factors

-- [TABLET NODE: SubdivisionContourTrace]
theorem SubdivisionContourTrace {V : Type*} {G : SimpleGraph V} (R : PolygonalEdgeRouting G)
    (n : G.edgeSet → ℕ) (H : SimpleGraph (V ⊕ (Σ e, Fin (n e+1))))
    [Fintype H.Dart] [DecidableEq H.Dart]
    (edge : (Σ e, Bool ⊕ Fin (n e)) ≃ H.edgeSet)
    (represented : ∀ s, (edge s).val =
      s((SubdivisionPiece R n s.1 s.2).1, (SubdivisionPiece R n s.1 s.2).2))
    (paths : ∀ e, ∃ p : Fin (n e+3) ↪ (V ⊕ (Σ e, Fin (n e+1))),
      p 0 = .inl (R.orient e).fst ∧ p (Fin.last _) = .inl (R.orient e).snd ∧
      (∀ k : Fin (n e+1), p k.castSucc.succ = .inr ⟨e,k⟩) ∧
      ∀ i : Fin (n e+2), H.Adj (p i.castSucc) (p i.succ))
    (rot π : Equiv.Perm H.Dart) (cyclic : ∀ v, rot.IsCycleOn {a | a.fst = v})
    (next : ∀ a, π a = rot a.symm) :
    let m := π.cycleFactorsFinset.card + (Finset.univ.filter fun d => π d = d).card
    ∃ (ρ : Equiv.Perm G.Dart) (l : Fin m → ℕ) (trace : (Σ c, Fin (l c+1)) ≃ G.Dart),
      (∀ v, ρ.IsCycleOn {d | d.fst = v}) ∧
      ∀ c i, trace ⟨c,i+1⟩ = ρ (trace ⟨c,i⟩).symm := by
-- BODY
  classical
  intro m
  let Old := {a : H.Dart // ∃ v, a.fst = Sum.inl v}
  let ori (e : G.edgeSet) (b : Bool) := bif b then (R.orient e).symm else R.orient e
  have und (e) (b) : (ori e b).edge = e.val := by
    cases b <;> simp [ori,R.represents]
  let sp (e : G.edgeSet) (b : Bool) := SubdivisionPiece R n e (.inl b)
  have sa (e b) : H.Adj (sp e b).1 (sp e b).2 := by
    change s((sp e b).1,(sp e b).2) ∈ H.edgeSet
    exact (represented ⟨e,.inl b⟩) ▸ (edge ⟨e,.inl b⟩).prop
  have src (e b) : (sp e b).1 = Sum.inl (ori e b).fst := by cases b <;> rfl
  let dart (e b) : H.Dart := ⟨sp e b,sa e b⟩
  let g : G.edgeSet × Bool → G.Dart := fun i => ori i.1 i.2
  let h : G.edgeSet × Bool → Old := fun i => ⟨dart i.1 i.2,_,src i.1 i.2⟩
  have gi : Function.Injective g := by
    rintro ⟨e,b⟩ ⟨f,c⟩ eq
    have eqe : e = f := Subtype.ext (((und e b).symm.trans
      (congrArg SimpleGraph.Dart.edge eq)).trans (und f c))
    subst f
    cases b <;> cases c <;> first
      | rfl
      | exact False.elim ((R.orient e).symm_ne eq)
      | exact False.elim ((R.orient e).symm_ne eq.symm)
  have gs : Function.Surjective g := by
    intro a
    let e : G.edgeSet := ⟨a.edge,a.edge_mem⟩
    rcases (SimpleGraph.dart_edge_eq_iff _ _).mp (R.represents e) with eq | eq
    · exact ⟨(e,false),eq⟩
    · exact ⟨(e,true),congrArg SimpleGraph.Dart.symm eq |>.trans a.symm_symm⟩
  have hi : Function.Injective h := by
    rintro ⟨e,b⟩ ⟨f,c⟩ eq
    have eqp : edge ⟨e,.inl b⟩ = edge ⟨f,.inl c⟩ := Subtype.ext
      (((represented ⟨e,.inl b⟩).trans (congrArg (fun a : Old => a.val.edge) eq)).trans
        (represented ⟨f,.inl c⟩).symm)
    obtain ⟨rfl,hh⟩ := Sigma.mk.inj_iff.mp (edge.injective eqp)
    exact congrArg (Prod.mk e) (Sum.inl.inj (eq_of_heq hh))
  have hs : Function.Surjective h := by
    rintro ⟨a,v,hv⟩
    obtain ⟨⟨e,s⟩,hs⟩ := edge.surjective ⟨a.edge,a.edge_mem⟩
    have repr := (represented ⟨e,s⟩).symm.trans (congrArg Subtype.val hs)
    cases s with
    | inl b =>
      rcases (SimpleGraph.dart_edge_eq_iff (dart e b) a).mp repr with eq | eq
      · exact ⟨(e,b),Subtype.ext eq⟩
      · have bad := congrArg (fun d : H.Dart => d.snd) eq
        change (sp e b).2 = a.fst at bad
        rw [hv] at bad
        exact False.elim (Sum.inr_ne_inl bad)
    | inr i =>
      rcases Sym2.eq_iff.mp repr with ⟨a₁,_⟩ | ⟨_,a₁⟩ <;>
        exact False.elim (Sum.inr_ne_inl (a₁.trans hv))
  let η := (Equiv.ofBijective g ⟨gi,gs⟩).symm.trans (Equiv.ofBijective h ⟨hi,hs⟩)
  have spoke (e b) : η (g (e,b)) = h (e,b) :=
    congrArg (Equiv.ofBijective h ⟨hi,hs⟩) ((Equiv.ofBijective g ⟨gi,gs⟩).symm_apply_apply _)
  have tail (a : G.Dart) : (η a).val.fst = Sum.inl a.fst := by
    obtain ⟨⟨e,b⟩,rfl⟩ := gs a
    rw [spoke]
    exact src e b
  have stays (a : H.Dart) : (rot a).fst = a.fst := (cyclic a.fst).1.mapsTo rfl
  let restr := rot.subtypePerm (p := fun a => ∃ v, a.fst = Sum.inl v) (fun a => by rw [stays])
  let ρ : Equiv.Perm G.Dart := η.trans (restr.trans η.symm)
  have transport (a : G.Dart) : (η (ρ a)).val = rot (η a).val :=
    congrArg Subtype.val (η.apply_symm_apply _)
  have order (v : V) : ρ.IsCycleOn {a | a.fst = v} := by
    have pow (a : G.Dart) (i : ℕ) : (η ((ρ ^ i) a)).val = (rot ^ i) (η a).val := by
      induction i with
      | zero => rfl
      | succ i ih => simp only [pow_succ',Equiv.Perm.mul_apply,transport,ih]
    have keep (a : G.Dart) : (ρ a).fst = a.fst := Sum.inl.inj (((tail _).symm.trans
      (congrArg (fun d : H.Dart => d.fst) (transport a))).trans ((stays _).trans (tail a)))
    refine ⟨⟨fun a ha => (keep a).trans ha, ρ.injective.injOn,
      fun a ha => ⟨ρ.symm a, ?_,ρ.apply_symm_apply _⟩⟩, ?_⟩
    · rw [Set.mem_ofPred_eq, ← keep, ρ.apply_symm_apply]; exact ha
    · intro a ha b hb
      obtain ⟨i,_,hi⟩ := ((cyclic (Sum.inl v)).2
        ((tail a).trans (congrArg Sum.inl ha)) ((tail b).trans (congrArg Sum.inl hb))).exists_pow_eq'
      exact ⟨i, by rw [zpow_natCast]; exact η.injective (Subtype.ext ((pow a i).trans hi))⟩
  suffices lists : ∃ (l : Fin m → ℕ) (trace : (Σ c, Fin (l c+1)) ≃ G.Dart),
      ∀ c i, trace ⟨c,i+1⟩ = ρ (trace ⟨c,i⟩).symm by
    obtain ⟨l,tr,ht⟩ := lists
    exact ⟨ρ,l,tr,order,ht⟩
  choose p left right mid consecutive using paths
  let seg (e) (i : Fin (n e+2)) : H.Dart := ⟨(p e i.castSucc,p e i.succ),consecutive e i⟩
  let walk (e) (b : Bool) (i : Fin (n e+2)) := bif b then (seg e i.rev).symm else seg e i
  have initial (e b) : walk e b 0 = (η (g (e,b))).val := by
    rw [spoke]
    apply SimpleGraph.Dart.ext
    cases b
    · exact Prod.ext (left e) (mid e 0)
    · simp only [walk,cond_true,Fin.rev_zero]
      exact Prod.ext (right e) (mid e (Fin.last _))
  have cover (a : H.Dart) : ∃ e b i, a = walk e b i := by
    obtain ⟨⟨e,k⟩,he⟩ := edge.surjective ⟨a.edge,a.edge_mem⟩
    have repr := (represented ⟨e,k⟩).symm.trans (congrArg Subtype.val he)
    suffices sides : ∃ i, (seg e i).edge = a.edge by
      obtain ⟨i,hi⟩ := sides
      rcases (SimpleGraph.dart_edge_eq_iff _ _).mp hi with eq | eq
      · exact ⟨e,false,i,eq.symm⟩
      · exact ⟨e,true,i.rev, by simpa [walk,eq]⟩
    cases k with
    | inl b =>
      have eq : (walk e b 0).edge = a.edge := by
        rw [initial,spoke]
        exact repr
      cases b with
      | false => exact ⟨0,eq⟩
      | true => exact ⟨_,(seg e (0 : Fin (n e+2)).rev).edge_symm.symm.trans eq⟩
    | inr i =>
      refine ⟨i.castSucc.succ,?_⟩
      change s(p e i.castSucc.castSucc.succ,p e i.succ.castSucc.succ) = a.edge
      rw [mid,mid]; exact repr
  have owner {e f : G.edgeSet} (i : Fin (n e+3)) (k : Fin (n f+1))
      (eq : p e i = .inr ⟨f,k⟩) : e = f := by
    induction i using Fin.cases with
    | zero => rw [left] at eq; exact (Sum.inl_ne_inr eq).elim
    | succ j =>
      induction j using Fin.lastCases with
      | last => change p e (Fin.last _) = _ at eq; rw [right] at eq; exact (Sum.inl_ne_inr eq).elim
      | cast j => rw [mid] at eq; exact (Sigma.mk.inj_iff.mp (Sum.inr.inj eq)).1
  have two (e) (k : Fin (n e+1)) (a : H.Dart) (atK : a.fst = .inr ⟨e,k⟩) :
      a = seg e k.succ ∨ a = (seg e k.castSucc).symm := by
    obtain ⟨f,b,i,rfl⟩ := cover a
    cases b
    · change p f i.castSucc = _ at atK
      obtain rfl : f = e := owner _ _ atK
      have eq := (p f).injective (atK.trans (mid f k).symm)
      have val := congrArg Fin.val eq
      exact Or.inl (congrArg (seg f) (Fin.ext val))
    · change p f i.rev.succ = _ at atK
      obtain rfl : f = e := owner _ _ atK
      have eq := (p f).injective (atK.trans (mid f k).symm)
      exact Or.inr (congrArg (fun j => (seg f j).symm) (Fin.succ_inj.mp eq))
  have swap (e) (k : Fin (n e+1)) :
      rot (seg e k.castSucc).symm = seg e k.succ ∧ rot (seg e k.succ) = (seg e k.castSucc).symm := by
    let a := seg e k.succ
    let b := (seg e k.castSucc).symm
    have ha : a.fst = Sum.inr ⟨e,k⟩ := mid e k
    have hb : b.fst = Sum.inr ⟨e,k⟩ := mid e k
    have ne : a ≠ b := by
      intro eq
      have h := congrArg Fin.val ((p e).injective (congrArg (fun d : H.Dart => d.snd) eq))
      change k.val+1+1 = k.val at h
      omega
    have c := cyclic (Sum.inr ⟨e,k⟩)
    have nt : Set.Nontrivial {x : H.Dart | x.fst = Sum.inr ⟨e,k⟩} := ⟨a,ha,b,hb,ne⟩
    exact ⟨(two e k _ ((stays b).trans hb)).resolve_right (c.apply_ne nt hb),
      (two e k _ ((stays a).trans ha)).resolve_left (c.apply_ne nt ha)⟩
  have step (e b) (i : Fin (n e+1)) : π (walk e b i.castSucc) = walk e b i.succ := by
    rw [next]
    cases b
    · exact (swap e i).1
    · simpa only [walk,cond_true,Fin.rev_castSucc,Fin.rev_succ,SimpleGraph.Dart.symm_symm]
        using (swap e i.rev).2
  have run (e b) (i : Fin (n e+2)) : (π ^ i.val) (η (g (e,b))).val = walk e b i := by
    induction i using Fin.induction with
    | zero => exact (initial e b).symm
    | succ i ih => rw [Fin.val_succ,pow_succ',Equiv.Perm.mul_apply,← step]; exact congrArg π ih
  let lift : G.Dart ↪ H.Dart := ⟨fun a => (η a).val, fun _ _ eq => η.injective (Subtype.ext eq)⟩
  let rev : Equiv.Perm G.Dart := ⟨SimpleGraph.Dart.symm,SimpleGraph.Dart.symm,
    SimpleGraph.Dart.symm_symm,SimpleGraph.Dart.symm_symm⟩
  let σ : Equiv.Perm G.Dart := rev.trans ρ
  have moves (a : H.Dart) : π a ≠ a := by
    rw [next]
    exact fun eq => a.adj.ne (((congrArg (fun x : H.Dart => x.fst) eq).symm).trans (stays _))
  have countEq : m = π.cycleFactorsFinset.card := by simp [m,moves]
  rw [countEq]
  apply FirstReturnContourLists lift π σ moves
  · intro a
    obtain ⟨e,b,i,rfl⟩ := cover a
    exact ⟨g (e,b),Equiv.Perm.SameCycle.symm (show π.SameCycle (lift (g (e,b))) (walk e b i) from
      ⟨(i.val : ℤ),by rw [zpow_natCast]; exact run ..⟩)⟩
  · intro a
    obtain ⟨⟨e,b⟩,rfl⟩ := gs a
    refine ⟨n e+2,by omega,?_,?_⟩
    · have atEnd : (walk e b (Fin.last _)).symm = (η (g (e,b)).symm).val := by
        cases b
        · have ht := initial e true
          simpa [walk,g,ori] using ht
        · have ht := initial e false
          simpa [walk,g,ori] using ht
      rw [pow_succ',Equiv.Perm.mul_apply]
      change π ((π ^ (Fin.last (n e+1)).val) (η (g (e,b))).val) = (η (ρ (g (e,b)).symm)).val
      rw [run,next,atEnd,transport]
    · intro j hj hj' hit
      obtain ⟨a,ha⟩ := hit
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj)
      let i : Fin (n e+1) := ⟨k,by omega⟩
      change (η a).val = (π ^ i.succ.val) (η (g (e,b))).val at ha
      rw [run] at ha
      have eq := (tail a).symm.trans (congrArg (fun a : H.Dart => a.fst) ha)
      cases b
      · exact Sum.inl_ne_inr (eq.trans (mid e i))
      · simp only [walk,cond_true,Fin.rev_succ] at eq
        exact Sum.inl_ne_inr (eq.trans (mid e i.rev))
