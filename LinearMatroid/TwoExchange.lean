import Std

/-! Strong base orderability for lower and upper quotas on a tree.
A list of pairs describes a bijection by its two projections.
An input with distinct leaf labels represents sets up to permutation. -/
namespace LinearMatroid.TwoExchange

abbrev Bag := List Nat
abbrev Pairs := List (Nat × Nat)

inductive Tree where
  | leaf (x : Nat)
  | join (s t : Tree)
  | quota (lo hi : Nat) (s : Tree)

def labels : Tree → Bag
  | .leaf x => [x]
  | .join s t => labels s ++ labels t
  | .quota _ _ s => labels s

def Fits : Tree → Bag → Prop
  | .leaf x, a => a = [] ∨ a = [x]
  | .join s t, a => ∃ b c, Fits s b ∧ Fits t c ∧ a.Perm (b ++ c)
  | .quota lo hi s, a => Fits s a ∧ lo ≤ a.length ∧ a.length ≤ hi

def Basis (s : Tree) (k : Nat) (a : Bag) := Fits s a ∧ a.length = k

theorem fits_perm {s : Tree} {a b : Bag} (h : Fits s a) (p : b.Perm a) : Fits s b := by
  induction s with
  | leaf x =>
    rcases h with rfl|rfl
    · exact .inl p.eq_nil
    · exact .inr (List.perm_singleton.mp p)
  | join l r =>
    obtain ⟨u,v,f,g,q⟩ := h
    exact ⟨u,v,f,g,p.trans q⟩
  | quota l u s ih => exact ⟨ih h.1, p.length_eq.symm ▸ h.2⟩

theorem distinct {s : Tree} {a : Bag} (h : Fits s a) (nd : (labels s).Nodup) :
    a ⊆ labels s ∧ a.Nodup := by
  induction s generalizing a with
  | leaf x => rcases h with rfl|rfl <;> simp [labels]
  | quota l u s ih => exact ih h.1 nd
  | join l r il ir =>
    obtain ⟨u,v,f,g,q⟩ := h
    obtain ⟨d,e,z⟩ := List.nodup_append.mp nd
    obtain ⟨a,b⟩ := il f d
    obtain ⟨c,j⟩ := ir g e
    refine ⟨?_,q.nodup_iff.mpr (List.nodup_append.mpr ⟨b,j,fun x hx y hy => z x (a hx) y (c hy)⟩)⟩
    intro x hx
    rcases List.mem_append.mp (q.subset hx) with h|h
    · exact List.mem_append_left _ (a h)
    · exact List.mem_append_right _ (c h)

def pick (f : Nat → Bool) (e : Nat × Nat) := if f e.1 then e.2 else e.1

/-- At a subtree, unmatched elements may be retained or dropped independently.
Only one colour will remain unmatched when the subtree is returned. -/
private structure Partial (s : Tree) (a b : Bag) (p : Pairs) (r t : Bag) : Prop where
  left : a.Perm (p.map Prod.fst ++ r)
  right : b.Perm (p.map Prod.snd ++ t)
  any : ∀ f u v, u.Sublist r → v.Sublist t → Fits s (p.map (pick f) ++ (u ++ v))

private theorem pair {s : Tree} {a b : Bag} {p : Pairs} {r t : Bag}
    (h : Partial s a b p r t) :
    ∃ q x y, Partial s a b q x y ∧ (x = [] ∨ y = []) := by
  induction r generalizing t p with
  | nil => exact ⟨_,_,_,h,.inl rfl⟩
  | cons x r ih =>
    cases t with
    | nil => exact ⟨_,_,_,h,.inr rfl⟩
    | cons y t =>
      apply ih (t:=t) (p:=(x,y)::p)
      refine ⟨h.left.trans List.perm_middle,h.right.trans List.perm_middle,?_⟩
      intro f u v hu hv
      simp only [List.map_cons,List.cons_append]
      cases e : f x
      · simp only [pick,e,Bool.false_eq_true,ite_false]
        exact fits_perm (h.any f _ _ (hu.cons_cons x) (hv.cons y)) List.perm_middle.symm
      · have w := h.any f _ _ (hu.cons x) (hv.cons_cons y)
        simp only [pick,e,ite_true]
        rw [← List.append_assoc] at w ⊢
        exact fits_perm w List.perm_middle.symm

private theorem interleave (a b c d : Bag) :
    ((a ++ b) ++ (c ++ d)).Perm ((a ++ c) ++ (b ++ d)) := by
  simp only [List.append_assoc]
  exact (List.perm_append_comm_assoc ..).append_left _

private theorem combine {s t : Tree} {a b c d r u v z : Bag} {p q : Pairs}
    (f : Partial s a b p r u) (g : Partial t c d q v z) :
    Partial (.join s t) (a++c) (b++d) (p++q) (r++v) (u++z) := by
  constructor
  · rw [List.map_append]; exact (f.left.append g.left).trans (interleave ..)
  · rw [List.map_append]; exact (f.right.append g.right).trans (interleave ..)
  · intro k i j hi hj
    obtain ⟨i₁,i₂,rfl,h₁,h₂⟩ := List.sublist_append_iff.mp hi
    obtain ⟨j₁,j₂,rfl,g₁,g₂⟩ := List.sublist_append_iff.mp hj
    rw [List.map_append]
    exact ⟨_,_, f.any k _ _ h₁ g₁,g.any k _ _ h₂ g₂,
      (List.Perm.append_left _ (interleave ..)).trans (interleave ..)⟩

private theorem singleton {x : Nat} {a : Bag} (h : a.Sublist [x]) : a = [] ∨ a = [x] := by
  cases h with
  | cons _ h => exact .inl (List.sublist_nil.mp h)
  | cons_cons _ h => simp [List.sublist_nil.mp h]

private theorem match_tree (s : Tree) {a b : Bag} (ha : Fits s a) (hb : Fits s b) :
    ∃ p r t, Partial s a b p r t ∧ (r = [] ∨ t = []) := by
  induction s generalizing a b with
  | leaf x =>
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
    · refine ⟨[],[],[],⟨.refl _,.refl _,?_⟩,.inl rfl⟩
      intro f u v hu hv; simp [Fits,List.sublist_nil.mp hu,List.sublist_nil.mp hv]
    · refine ⟨[],[],[x],⟨.refl _,.refl _,?_⟩,.inl rfl⟩
      intro f u v hu hv; rw [List.sublist_nil.mp hu]; exact singleton hv
    · refine ⟨[],[x],[],⟨.refl _,.refl _,?_⟩,.inr rfl⟩
      intro f u v hu hv; rw [List.sublist_nil.mp hv,List.append_nil]; exact singleton hu
    · refine ⟨[(x,x)],[],[],⟨.refl _,.refl _,?_⟩,.inl rfl⟩
      intro f u v hu hv; simp [Fits,List.sublist_nil.mp hu,List.sublist_nil.mp hv,pick]
  | join l r il ir =>
    obtain ⟨a₁,a₂,h₁,h₂,pa⟩ := ha
    obtain ⟨b₁,b₂,g₁,g₂,pb⟩ := hb
    obtain ⟨p,x,y,h,_⟩ := il h₁ g₁
    obtain ⟨q,u,v,g,_⟩ := ir h₂ g₂
    have z := combine h g
    exact pair (p:=p++q) (r:=x++u) (t:=y++v) ⟨pa.trans z.left,pb.trans z.right,z.any⟩
  | quota l u s ih =>
    obtain ⟨p,x,y,h,one⟩ := ih ha.1 hb.1
    refine ⟨p,x,y,⟨h.left,h.right,?_⟩,one⟩
    intro f r t hr ht
    refine ⟨h.any f _ _ hr ht,?_⟩
    have e := h.left.length_eq
    have d := h.right.length_eq
    have := ha.2
    have := hb.2
    have := hr.length_le
    have := ht.length_le
    simp only [List.length_append,List.length_map] at e d ⊢
    rcases one with rfl|rfl <;> simp only [List.length_nil] at * <;> omega


/-- The projections enumerate both bases without repetition. Selecting the
second endpoint for an arbitrary subset of first endpoints gives a basis.
The complementary choice gives the other exchanged basis. -/
theorem strongly_orderable {s : Tree} {k : Nat} {a b : Bag} (nd : (labels s).Nodup)
    (ha : Basis s k a) (hb : Basis s k b) :
    ∃ p : Pairs, a.Perm (p.map Prod.fst) ∧ b.Perm (p.map Prod.snd) ∧
      (p.map Prod.fst).Nodup ∧ (p.map Prod.snd).Nodup ∧
      ∀ f, Basis s k (p.map (pick f)) := by
  obtain ⟨p,x,y,h,one⟩ := match_tree s ha.1 hb.1
  have e := h.left.length_eq
  have d := h.right.length_eq
  rw [ha.2,List.length_append,List.length_map] at e
  rw [hb.2,List.length_append,List.length_map] at d
  have empty : x = [] ∧ y = [] := by
    rcases one with rfl|rfl <;> simp only [List.length_nil] at e d
    · exact ⟨rfl,List.length_eq_zero_iff.mp (by omega)⟩
    · exact ⟨List.length_eq_zero_iff.mp (by omega),rfl⟩
  rcases empty with ⟨rfl,rfl⟩
  have l := h.left
  have r := h.right
  rw [List.append_nil] at l r
  refine ⟨p,l,r,l.nodup_iff.mp (distinct ha.1 nd).2,
    r.nodup_iff.mp (distinct hb.1 nd).2,fun f => ⟨?_,?_⟩⟩
  · simpa using h.any f [] [] (.refl _) (.refl _)
  · simpa using (l.length_eq.symm.trans ha.2)

private theorem unchanged {x : Nat} {p : Pairs} (hx : x ∉ p.map Prod.fst) :
    p.map (pick (fun y => decide (y = x))) = p.map Prod.fst := by
  apply List.map_congr_left
  intro a ha
  have ne : a.1 ≠ x := fun e => hx (List.mem_map.mpr ⟨a,ha,e⟩)
  simp [pick,ne]

/-- The ordinary basis exchange axiom, with the exchanged set represented
by prepending the new label after erasing the old one. -/
theorem exchange {s : Tree} {k : Nat} {a b : Bag} (nd : (labels s).Nodup)
    (ha : Basis s k a) (hb : Basis s k b) {x : Nat} (hx : x ∈ a) (out : x ∉ b) :
    ∃ y ∈ b, y ∉ a ∧ Basis s k (y :: a.erase x) := by
  obtain ⟨p,pa,pb,da,_,switch⟩ := strongly_orderable nd ha hb
  obtain ⟨⟨z,y⟩,hz,rfl⟩ := List.mem_map.mp (pa.subset hx)
  have hy := pb.symm.subset (List.mem_map_of_mem (f:=Prod.snd) hz)
  change y ∈ b at hy
  change z ∉ b at out
  obtain ⟨u,v,rfl⟩ := List.mem_iff_append.mp hz
  rw [List.map_append,List.map_cons] at da pa
  have pe := pa.trans List.perm_middle
  have dis := (List.nodup_cons.mp (List.perm_middle.nodup_iff.mp da)).1
  simp only [List.mem_append,not_or] at dis
  obtain ⟨du,dv⟩ := dis
  specialize switch (fun j => decide (j = z))
  rw [List.map_append,List.map_cons,unchanged du,unchanged dv,
    show pick (fun j => decide (j = z)) (z,y) = y by simp [pick]] at switch
  have er := pe.erase z
  rw [List.erase_cons_head] at er
  have sw := (er.cons y).trans List.perm_middle.symm
  have fit := fits_perm switch.1 sw
  refine ⟨y,hy,?_,fit,sw.length_eq.trans switch.2⟩
  intro h
  have ne : y ≠ z := fun e => out (e ▸ hy)
  exact (List.nodup_cons.mp (distinct fit nd).2).1 ((List.mem_erase_of_ne ne).mpr h)

end LinearMatroid.TwoExchange
