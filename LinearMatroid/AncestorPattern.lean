import LinearMatroid.PackingComb

/-! Preserve the branching in the nonzero case of the packing graph lemma. -/
namespace LinearMatroid.AncestorPattern
open PackingComb ChainThinning
variable {α V B : Type} {R Sep : α → α → Prop} {E : V → V → Prop}

/-- Rows meet their own column and both descendant column sets.
The child rectangles are disjoint with no cross entries. -/
inductive Pattern (E : V → V → Prop) : Nat → Region V → Region V → Prop
  | nil : Pattern E 0 (fun _ => False) (fun _ => False)
  | fork {h : Nat} {A B C D : Region V} {x y : V}
    (left : Pattern E h A B) (right : Pattern E h C D)
    (block : ∀ i j, A i ∨ B i → C j ∨ D j → ¬ Touch E j i)
    (top : ∀ j, Fork y B D j → x ≠ j ∧ E x j)
    (side : ∀ i, A i ∨ C i ∨ B i ∨ D i → ¬ Touch E i y) :
    Pattern E (h+1) (Fork x A C) (Fork y B D)

def Occurs (p : Paths R Sep E B) (X : Region α) (r : B) (v : V) :=
  ∃ i j, X i ∧ X j ∧ R i j ∧ v = p.p i j r

private theorem separate (p : Paths R Sep E B) {A C : Region α}
    (cross : ∀ i j, A i → C j → Sep i j) {r s : B} {x y : V}
    (ax : Occurs p A r x) (cy : Occurs p C s y) : ¬ Touch E y x := by
  obtain ⟨i,j,ai,_,ij,rfl⟩ := ax
  obtain ⟨k,l,ck,_,kl,rfl⟩ := cy
  exact p.separate i j k l (cross i k ai ck) ij kl s r

private theorem inc (p : Paths R Sep E B) {A C : Region α} (sub : Inc A C)
    {r : B} {x : V} (h : Occurs p A r x) : Occurs p C r x := by
  obtain ⟨i,j,ai,aj,ij,e⟩ := h
  exact ⟨i,j,sub _ ai,sub _ aj,ij,e⟩

private theorem pair {X : Region α} {n : Nat} (t : Tree R Sep (n+2) X)
    (p : Paths R Sep E B) (s : B) : ∃ y, Occurs p X s y := by
  cases t with
  | @node a _ _ _ l _ d _ =>
    cases l with
    | @node b _ _ _ _ _ _ _ =>
      exact ⟨_,a,b,.inl rfl,.inr (.inl (.inl rfl)),d _ (.inl (.inl rfl)),rfl⟩

theorem branch (sym : ∀ x y, E x y → E y x) (p : Paths R Sep E B) (r s : B)
    {X : Region α} (h : Nat) (t : Tree R Sep (3*h+2) X) (hit : Hit p X r s) :
    ∃ A C, Pattern E h A C ∧ Inc A (Occurs p X r) ∧ Inc C (Occurs p X s) := by
  induction h generalizing X with
  | zero => exact ⟨_,_,.nil,fun _ a => False.elim a,fun _ a => False.elim a⟩
  | succ h ih =>
    rw [show 3*(h+1)+2 = 3*h+2+1+1+1 by omega] at t
    cases t with
    | @node a _ T U first _ da _ =>
      cases first with
      | @node b _ I J privateSide recurse db sides =>
        cases privateSide with
        | @node gi _ I₁ I₂ one two _ dis =>
          cases recurse with
          | @node gj _ J₁ J₂ left right _ sep =>
            let I := Fork gi I₁ I₂
            let J := Fork gj J₁ J₂
            let X := Fork a (Fork b I J) U
            have xa : X a := .inl rfl
            have xb : X b := .inr (.inl (.inl rfl))
            have ab : R a b := da _ (.inl (.inl rfl))
            let x := p.p a b r
            have ox : Occurs p X r x := ⟨a,b,xa,xb,ab,rfl⟩
            have extend : Inc (fun i => I i ∨ J i) X := fun _ q => .inr (.inl (.inr q))
            have subI : Inc I X := fun i h => extend i (.inl h)
            have subJ : Inc J X := fun i h => extend i (.inr h)
            have link (v : V) (ov : Occurs p (fun i => I i ∨ J i) s v) : Touch E x v := by
              obtain ⟨i,j,mi,mj,ij,rfl⟩ := ov
              exact hit a b i j xa xb (extend _ mi) (extend _ mj) ab (db _ mi) ij
            obtain ⟨y,oy⟩ := pair one p s
            obtain ⟨z,oz⟩ := pair two p s
            have yi : Occurs p I s y := inc p (fun _ v => .inr (.inl v)) oy
            have zi : Occurs p I s z := inc p (fun _ v => .inr (.inr v)) oz
            have xy := link y (inc p (fun _ v => .inl v) yi)
            have xz := link z (inc p (fun _ v => .inl v) zi)
            have ne : x ≠ y := by
              intro eq
              rw [eq] at xz
              exact separate p dis oy oz (xz.elim (fun e => .inl e.symm) (fun e => .inr (sym _ _ e)))
            have jl : Inc J₁ J := fun _ v => .inr (.inl v)
            have jr : Inc J₂ J := fun _ v => .inr (.inr v)
            have child {K} (sub : Inc K J) : Hit p K r s :=
              fun i j k l ai aj ak al => hit i j k l (subJ i (sub i ai)) (subJ j (sub j aj))
                (subJ k (sub k ak)) (subJ l (sub l al))
            obtain ⟨A,B₁,pa,ra,cb⟩ := ih left (child jl)
            obtain ⟨C,D,pc,rc,cd⟩ := ih right (child jr)
            have row (i) (m : A i ∨ C i) : Occurs p J r i :=
              m.elim (fun h => inc p jl (ra i h)) (fun h => inc p jr (rc i h))
            have col (i) (m : B₁ i ∨ D i) : Occurs p J s i :=
              m.elim (fun h => inc p jl (cb i h)) (fun h => inc p jr (cd i h))
            refine ⟨_,_,.fork (x := x) (y := y) pa pc ?_ ?_ ?_,?_,?_⟩
            · intro i j l u
              rcases l with m|m <;> rcases u with n|n
              · exact separate p sep (ra i m) (rc j n)
              · exact separate p sep (ra i m) (cd j n)
              · exact separate p sep (cb i m) (rc j n)
              · exact separate p sep (cb i m) (cd j n)
            · intro j hj
              rcases hj with rfl|m
              · exact ⟨ne,xy.resolve_left ne⟩
              have diff : x ≠ j := by
                intro eq
                rw [eq] at xy
                exact separate p sides yi (col j m) xy
              exact ⟨diff,(link j (inc p (fun _ v => .inr v) (col j m))).resolve_left diff⟩
            · intro i hi
              rcases hi with m|m|m
              · exact separate p sides yi (row i (.inl m))
              · exact separate p sides yi (row i (.inr m))
              · exact separate p sides yi (col i m)
            · intro i hi
              exact hi.elim (fun e => e.symm ▸ ox) (fun h => inc p subJ (row i h))
            · intro i hi
              exact hi.elim (fun e => e.symm ▸ inc p subI yi) (fun h => inc p subJ (col i h))

/-- A uniform threshold to force the complete ancestor incidence
pattern. Sides of the bipartition need not be specified in advance. -/
theorem extract (L m : Nat) :
    ∃ n, ∀ (α V : Type) (R Sep : α → α → Prop) (E : V → V → Prop)
      (U : α → Region V), Order R Sep → (∀ i j k, R i j → R j k → R i k) →
      Diameter E L → (∀ x y, E x y → E y x) →
      (∀ i, ∃ x, U i x) →
      (∀ i x y, U i x → U i y → ∃ k, Walk E (U i) x y k) →
      (∀ i j, R i j → Inc (U j) (U i)) →
      (∀ i j, Sep i j → ∀ x y, U i x → U j y → ¬ Touch E y x) →
      ∀ X, Tree R Sep n X → ∃ A C, Pattern E m A C := by
  let B := Fin (L+1)
  let bs := List.finRange (L+1)
  let bits := bs.flatMap (fun x => bs.map (fun y => (x,y)))
  have full (x : B × B) : x ∈ bits :=
    List.mem_flatMap.mpr ⟨x.1,List.mem_finRange _,List.mem_map.mpr ⟨x.2,List.mem_finRange _,rfl⟩⟩
  obtain ⟨n,ok⟩ := positive bits full L (3*m+2)
  refine ⟨n,?_⟩
  intro α V R Sep E U ord trans diam sym ne conn sub sep X tree
  obtain ⟨p⟩ := pathChoice U diam ne conn sub sep
  obtain ⟨_,r,s,u,w⟩ := ok α V R Sep E ord trans diam p X tree
  obtain ⟨A,C,pat,_⟩ := branch sym p r s m u w
  exact ⟨A,C,pat⟩
end LinearMatroid.AncestorPattern
