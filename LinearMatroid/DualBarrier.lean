import LinearMatroid.RouteBarrier

/-! Protection through a reverse price completion. The names in Cut
still refer to the original sides. A row of the reverse round is
an original column, with prices reversed on original winners. -/

namespace LinearMatroid.RouteBarrier
variable {Y X : Type} {E : Y → X → Prop} {a : Y → Nat}

def dualMove (r : Round (fun x y => E y x) a) (z x : X) :=
  r.row z ∧ r.row x ∧ Walk r (r.f x) (r.f z)

variable (c : Cut Y X) {r : Round (fun x y => E y x) a}

/-- With a preorder traversal, an external winner adjacent inside
comes earlier than every internal winner. The active left witness
has a most expensive neighbour earlier than every internal winner. -/
def separated (a : Y → Nat) (E : Y → X → Prop) :=
  ∀ y x, ¬c.inside y → E y x → c.right x → ∀ i, c.inside i → a i < a y

def dualProtected (r : Round (fun x y => E y x) a) (ws : List (Rel X)) :=
  ∀ W ∈ ws, ∀ u x, c.right u → W u x → c.right x → r.row x →
    ∃ v z, c.parent v ∧ W v z ∧ r.row z ∧ ∀ i, c.inside i → a i < a (r.f z)

theorem dualAdvance {ws : List (Rel X)} (old : safe c E ws)
    (sep : separated c a E) (ok : dualProtected c r ws) :
    safe c (fun y x => next r x y) (ws ++ ws.map (fun W => extend W (dualMove r))) := by
  classical
  have insideF : ∀ x y, r.row x → r.col y → c.inside y → E y x → c.inside (r.f x) := by
    intro x y hx hy i e
    apply Classical.byContradiction
    intro out
    have lt := sep _ _ out (r.valid _ hx).1 (old.1 _ _ i e) y i
    have le := r.least x hx y e hy
    exact Nat.not_le_of_lt lt le
  have insideQ : ∀ y, r.col y → c.inside y → c.inside (r.q y) := by
    intro y hy i
    obtain ⟨z,hz,e,eq⟩ := r.att _ hy
    rw [← eq]
    exact insideF z y hz hy i e
  have outsideQ : ∀ y, r.col y → ¬c.inside y → ¬c.inside (r.q y) := by
    intro y hy out i
    obtain ⟨x,hx,e,eq⟩ := r.att _ hy
    have h := old.1 _ _ (show c.inside (r.f x) from eq.symm ▸ i) (r.valid _ hx).1
    obtain ⟨W,m,⟨u,hu,w⟩,all⟩ := old.2 y x out e h
    obtain ⟨v,z,hv,wz,hz,lt⟩ := ok W m u _ hu w h hx
    exact Nat.not_le_of_lt (lt _ i) (r.high _ hz y (all v z hv wz) hy)
  have noEntry : ∀ {u v}, Walk r u v → c.inside v → c.inside u := by
    intro u v p
    induction p with
    | start => exact id
    | step _ hx e hy ih => exact fun i => ih (insideF _ _ hx hy i e)
    | back p ih =>
      intro i
      exact ih (Classical.byContradiction fun out => outsideQ _ (last p) out i)
  constructor
  · rintro y x i (e|⟨hx,w⟩)
    · exact old.1 _ _ i e
    · exact old.1 _ _ (noEntry w i) (r.valid _ hx).1
  intro y x out e h
  rcases e with e|⟨hx,p⟩
  · obtain ⟨W,m,t⟩ := old.2 _ _ out e h
    exact ⟨W,List.mem_append_left _ m,t.1,fun u v a w => .inl (t.2 u v a w)⟩
  have exit : ∀ {j}, Walk r (r.f x) j → ¬c.inside j →
      ∃ z k, r.row z ∧ c.right z ∧ ¬c.inside k ∧ E k z ∧
        Walk r (r.f x) (r.f z) ∧ r.col k ∧ Walk r k j := by
    intro j w
    induction w with
    | start hc =>
      exact fun o => ⟨x,_,hx,h,o,(r.valid _ hx).1,.start hc,hc,.start hc⟩
    | @step z k path hz edge hk ih =>
      intro o
      by_cases i : c.inside (r.f z)
      · exact ⟨z,k,hz,old.1 _ _ i (r.valid _ hz).1,o,edge,path,hk,.start hk⟩
      · obtain ⟨t,l,ht,rt,ol,el,pt,hl,w⟩ := ih i
        exact ⟨t,l,ht,rt,ol,el,pt,hl,.step w hz edge hk⟩
    | back path ih =>
      intro o
      obtain ⟨t,l,ht,rt,ol,el,pt,hl,w⟩ := ih (fun i => o (insideQ _ (last path) i))
      exact ⟨t,l,ht,rt,ol,el,pt,hl,.back w⟩
  obtain ⟨z,k,hz,rz,ok',edge,path,hk,tail⟩ := exit p out
  obtain ⟨W,m,⟨u,hu,d⟩,all⟩ := old.2 k z ok' edge rz
  refine ⟨extend W (dualMove r),List.mem_append_right _ (List.mem_map_of_mem m),
    ⟨u,hu,z,d,hz,hx,path⟩,?_⟩
  rintro v t hv ⟨s,ds,hs,ht,l⟩
  exact .inr ⟨ht,join (.step l hs (all v s hv ds) hk) tail⟩

end LinearMatroid.RouteBarrier

namespace LinearMatroid.RouteBarrier
variable {Y X : Type} {E : Y → X → Prop} {b : X → Nat}

/-- Every walk stays at or above its starting price. A back move
alone need not be monotone. -/
theorem floorPrice {r : Round E b} {y x} (hy : r.row y) (p : Walk r (r.f y) x) :
    b (r.f y) ≤ b x := by
  have aux : ∀ {z}, Walk r (r.f y) z →
      b (r.f y) ≤ b (r.q z) ∧ b (r.f y) ≤ b z := by
    intro z w
    induction w with
    | start => rw [r.fix _ hy]; exact ⟨Nat.le_refl _,Nat.le_refl _⟩
    | step _ ht e c ih =>
      exact ⟨Nat.le_trans ih.2 (r.high _ ht _ e c),Nat.le_trans ih.2 (r.least _ ht _ e c)⟩
    | back w ih =>
      obtain ⟨i,hi,_,eq⟩ := r.att _ (last w)
      refine ⟨?_,ih.1⟩
      rw [← eq,r.fix _ hi,eq]
      exact ih.1
  exact (aux p).2

/-- Ranks increase on X and decrease on Y. A graph edge always
satisfies N < a y + b x when a y = N - rank y. -/
def ordered (N : Nat) (a : Y → Nat) (b : X → Nat) (E : Y → X → Prop) :=
  ∀ y x, E y x → N < a y + b x

structure Layout (c : Cut Y X) (N : Nat) (a : Y → Nat) (b : X → Nat) (left : X → Prop)
    where
  parentLeft : ∀ x, left x → c.parent x
  before : ∀ x t, left x → c.right t → b x < b t
  earlier : ∀ y x, ¬c.inside y → c.right x → N < a y + b x →
    ∀ i, c.inside i → a i < a y
  sibling : ∀ z i, left z → c.inside i → a i + b z ≤ N

def mirror (c : Cut Y X) (left active : X → Prop) (ws : List (Rel X)) :=
  ∀ W ∈ ws, ∀ u x, c.right u → W u x → c.right x → active x →
    ∃ v z, left v ∧ W v z ∧ left z ∧ active z

def addWords (ws : List (Rel X)) (D : Rel X) := ws ++ ws.map (fun W => extend W D)

inductive Run (c : Cut Y X) (left : X → Prop) (a : Y → Nat) (b : X → Nat)
    (start : Y → X → Prop) : Nat → (Y → X → Prop) → List (Rel X) → Prop
  | init : Run c left a b start 0 start [Eq]
  | forward {n E ws} (p : Run c left a b start n E ws)
      (r : Round E b) (pass : mirror c left r.col ws) :
      Run c left a b start (n+1) (next r) (addWords ws (Walk r))
  | reverse {n E ws} (p : Run c left a b start n E ws)
      (r : Round (fun x y => E y x) a) (pass : mirror c left r.row ws) :
      Run c left a b start (n+1) (fun y x => next r x y) (addWords ws (dualMove r))

theorem alternating {c : Cut Y X} {N n : Nat} {a : Y → Nat} {left : X → Prop}
    {start : Y → X → Prop} {ws : List (Rel X)}
    (lay : Layout c N a b left) (ord : ordered N a b start) (init : safe c start [Eq])
    (run : Run c left a b start n E ws) :
    ordered N a b E ∧ safe c E ws ∧ ws.length = 2^n := by
  induction run with
  | init => exact ⟨ord,init,by simp⟩
  | forward p r pass ih =>
    obtain ⟨o,s,len⟩ := ih
    refine ⟨?_,advance c s ?_,by simp [addWords,len,Nat.pow_succ,Nat.mul_two]⟩
    · rintro y x (e|⟨hy,w⟩)
      · exact o y x e
      · have := o y _ (r.valid _ hy).1
        have := floorPrice hy w
        omega
    · intro W m u x hu w h hx
      obtain ⟨v,z,hv,d,hz,az⟩ := pass W m u x hu w h hx
      exact ⟨v,z,lay.parentLeft _ hv,d,az,fun t ht => lay.before z t hz ht⟩
  | reverse p r pass ih =>
    obtain ⟨o,s,len⟩ := ih
    refine ⟨?_,dualAdvance c s ?_ ?_,by simp [addWords,len,Nat.pow_succ,Nat.mul_two]⟩
    · rintro y x (e|⟨hx,w⟩)
      · exact o y x e
      · have := o _ x (r.valid _ hx).1
        have := floorPrice hx w
        omega
    · exact fun y x out e h => lay.earlier y x out h (o y x e)
    · intro W m u x hu w h hx
      obtain ⟨v,z,hv,d,hz,az⟩ := pass W m u x hu w h hx
      refine ⟨v,z,lay.parentLeft _ hv,d,az,?_⟩
      intro i hi
      have := lay.sibling z i hz hi
      have := o _ z (r.valid _ az).1
      omega

end LinearMatroid.RouteBarrier
