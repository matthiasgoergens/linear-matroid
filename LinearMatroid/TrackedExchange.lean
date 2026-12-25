import LinearMatroid.ComponentMinor

namespace LinearMatroid.Runnable.ExchangeCuts

/-- The current minor has exactly the induced exchange graph of a
fixed global basis. The witness basis is local to this minor. -/
structure Tracked (r : List Nat → Nat) (edge : Nat → Nat → Prop)
    (C L : List Nat) : Prop where
  nd : L.Nodup
  witness : ∃ B, Basis r C L B ∧ ∀ x y, Exchange r C L B x y ↔
      edge x y ∧ x ∈ L ∧ y ∈ L

variable {r : List Nat → Nat} {edge : Nat → Nat → Prop} {C L g : List Nat}

theorem Tracked.component (h : Tracked r edge C L) (law : Lawful r)
    (hg : g ∈ components r C L) :
    Tracked r edge C g ∧ g ⊆ L ∧
      ∀ x ∈ L, ∀ y ∈ L, edge x y → (x ∈ g ↔ y ∈ g) := by
  obtain ⟨B,b,e⟩ := h.witness
  obtain ⟨sub,nd,closed,D,base,exact'⟩ := componentExact law h.nd b hg
  refine ⟨⟨nd,D,base,?_⟩,sub, fun x hx y hy ex => closed x y ((e x y).mpr ⟨ex,hx,hy⟩)⟩
  intro x y
  rw [exact',e]
  exact ⟨fun z => ⟨z.1.1,z.2⟩, fun z => ⟨⟨z.1,sub z.2.1,sub z.2.2⟩,z.2⟩⟩

theorem Tracked.relist (h : Tracked r edge C L) (law : Lawful r)
    {C' L' : List Nat} (c : C.Perm C') (l : L.Perm L') : Tracked r edge C' L' := by
  obtain ⟨B,b,e⟩ := h.witness
  have tail (A : List Nat) : r (A ++ C) = r (A ++ C') :=
    law.ext _ _ (by intro x; simp only [List.mem_append,c.mem_iff])
  have base := law.ext C C' (fun _ => c.mem_iff)
  have total : r (L ++ C) = r (L' ++ C') :=
    law.ext _ _ (by intro x; simp only [List.mem_append,c.mem_iff,l.mem_iff])
  refine ⟨l.nodup h.nd, B, ⟨fun _ hx => l.subset (b.1 hx), b.2.1, ?_, ?_⟩, ?_⟩
  · rw [← tail,← base,b.2.2.1]
  · rw [← tail,← total,b.2.2.2]
  intro x y
  have swap := tail (y :: B.filter (· != x))
  rw [List.cons_append,List.cons_append] at swap
  specialize e x y
  simp only [Exchange,l.mem_iff,tail,swap] at e
  exact e

theorem Tracked.cut (h : Tracked r edge C L) (law : Lawful r)
    {early late : List Nat} (perm : (early ++ late).Perm L)
    (closed : ∀ x y, edge x y → y ∈ early → x ∈ L → x ∈ early) :
    Tracked r edge C early ∧ Tracked r edge (early ++ C) late := by
  obtain ⟨B,b,e⟩ := h.witness
  let p := fun x => decide (x ∈ early)
  let q := fun x => !p x
  have t := (tight law b p).mpr (by
    intro x y ex py
    exact decide_eq_true (closed x y ((e _ _).mp ex).1 (of_decide_eq_true py) (b.1 ex.1)))
  obtain ⟨lo,hi⟩ := children law b t
  have l : Tracked r edge C (L.filter p) := by
    refine ⟨List.Pairwise.filter _ h.nd,_,lo,?_⟩
    intro x y
    rw [lowEdges law b t,e,List.mem_filter,List.mem_filter]
    grind
  have u : Tracked r edge (L.filter p ++ C) (L.filter q) := by
    refine ⟨List.Pairwise.filter _ h.nd,_,hi,?_⟩
    intro x y
    rw [highEdges law b t,e,List.mem_filter,List.mem_filter]
    simp only [q,Bool.not_eq_true']
    grind
  have sep := (List.nodup_append.mp (perm.nodup_iff.mpr h.nd)).2.2
  have on : early.filter p = early := List.filter_eq_self.mpr fun _ m => decide_eq_true m
  have off : late.filter p = [] := List.filter_eq_nil_iff.mpr fun x m =>
    fun hp => sep x (of_decide_eq_true hp) x m rfl
  have on' : late.filter q = late := List.filter_eq_self.mpr fun x m => by
    simp [q,p,show x ∉ early from fun k => sep x k x m rfl]
  have off' : early.filter q = [] := List.filter_eq_nil_iff.mpr fun x m => by simp [q,p,m]
  have lp : (L.filter p).Perm early := by
    simpa only [List.filter_append,on,off,List.append_nil] using perm.symm.filter p
  have up : (L.filter q).Perm late := by
    simpa only [List.filter_append,on',off',List.nil_append] using perm.symm.filter q
  exact ⟨l.relist law (.refl _) lp,u.relist law (lp.append_right _) up⟩

end LinearMatroid.Runnable.ExchangeCuts
