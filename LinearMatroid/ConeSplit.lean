import LinearMatroid.ImprovingCuts

/-! Compress improving exchanges to inverted pairs of certificate endpoints. -/
namespace LinearMatroid.ConeSplit
open LocalOrder Freeze
variable {α β : Type} {P F : α → α → Prop} {B S : Mask α}

/-- P is reflexive here. F consists of the added certificate edges. -/
inductive Path (P F : α → α → Prop) : α → α → Prop
  | old {x y} : P x y → Path P F x y
  | newEdge {x y} : F x y → Path P F x y
  | join {x y z} : Path P F x y → Path P F y z → Path P F x z

structure Core (P F : α → α → Prop) (B S : Mask α) where
  refl : ∀ x, P x x
  tr : ∀ x y z, P x y → P y z → P x z
  ends : ∀ x y, F x y → B x ∧ S x ∧ ¬ B y ∧ S y

theorem compress (c : Core P F B S) {x y : α} (h : Path P F x y) :
    P x y ∨ ∃ s t, B s ∧ S s ∧ ¬ B t ∧ S t ∧
      P x s ∧ Path P F s t ∧ P t y := by
  induction h with
  | old p => exact .inl p
  | @newEdge a b f =>
    obtain ⟨u,v,w,z⟩ := c.ends a b f
    exact .inr ⟨a,b,u,v,w,z,c.refl a,.newEdge f,c.refl b⟩
  | @join a b d _ _ l r =>
    rcases l with p | ⟨s,t,i,j,k,m,u,v,w⟩ <;>
      rcases r with q | ⟨g,h,i',j',k',m',u',v',w'⟩
    · exact .inl (c.tr _ _ _ p q)
    · exact .inr ⟨g,h,i',j',k',m',c.tr _ _ _ p u',v',w'⟩
    · exact .inr ⟨s,t,i,j,k,m,u,v,c.tr _ _ _ w q⟩
    · exact .inr ⟨s,h,i,j,k',m',u,.join v (.join (.old (c.tr _ _ _ w u')) v'),w'⟩

/-- On the core only the endpoint itself can serve as its anchor. -/
def Attached (S : Mask α) (x s : α) := S x → x = s

theorem anchor (c : Core P F B S) {x y : α} (bx : B x) (by' : ¬ B y)
    (h : Path P F x y) (np : ¬ P x y) :
    ∃ s t, B s ∧ S s ∧ ¬ B t ∧ S t ∧ P x s ∧ Path P F s t ∧ P t y ∧
      Attached S x s ∧ Attached S y t := by
  obtain ⟨s,t,i,j,k,m,u,v,w⟩ := (compress c h).resolve_left np
  by_cases a : S x <;> by_cases b : S y
  · exact ⟨x,y,bx,a,by',b,c.refl _,h,c.refl _,fun _ => rfl,fun _ => rfl⟩
  · exact ⟨x,t,bx,a,k,m,c.refl _,.join (.old u) v,w,fun _ => rfl,fun z => (b z).elim⟩
  · exact ⟨s,y,i,j,by',b,u,.join v (.old w),c.refl _,fun z => (a z).elim,fun _ => rfl⟩
  · exact ⟨s,t,i,j,k,m,u,v,w,fun z => (a z).elim,fun z => (b z).elim⟩

/-- U is a cheap prefix. A spanning partition need only put each active
pair and its two cones in one block. -/
theorem localize (c : Core P F B S) (block : α → β) (U : Mask α)
    (ideal : ∀ a b, P a b → U b → U a)
    (grouped : ∀ s t, B s → S s → ¬ B t → S t → Path P F s t → ¬ U s → U t →
      ∀ x y, B x → ¬ B y → P x s → P t y → Attached S x s → Attached S y t →
        block x = block y)
    {x y : α} (bx : B x) (ny : ¬ B y) (h : Path P F x y)
    (late : ¬ U x) (early : U y) : block x = block y := by
  obtain ⟨s,t,i,j,k,m,u,v,w,a,b⟩ := anchor c bx ny h (fun p => late (ideal _ _ p early))
  exact grouped s t i j k m v (fun z => late (ideal _ _ u z)) (ideal _ _ w early)
    x y bx ny u w a b

/-- A local greedy winner survives globally. For a basis label its
support is itself, so only nonbasis supports need paths. -/
theorem lift (c : Core P F B S) (block : α → β) (d : β)
    (M : Rank α) (support : α → Mask α)
    (ins : ∀ y b, support y b → B b)
    (span : ∀ y, M.r (add y (support y)) ≤ M.r (support y))
    (paths : ∀ y b, support y b → b ≠ y → ¬ B y ∧ Path P F b y)
    (x : α) (l : List α)
    (ideal : ∀ a b, P a b → b ∈ l → a ∈ l)
    (grouped : ∀ s t, B s → S s → ¬ B t → S t → Path P F s t → s ∉ l → t ∈ l →
      ∀ a b, B a → ¬ B b → P a s → P t b → Attached S a s → Attached S b t →
        block a = block b)
    (winner : pick M (fun b => B b ∧ ¬ block b = d) (fun b => block b = d) x l) :
    takeItem M allItems x l := by
  apply ImprovingCuts.lift M B (fun b => block b = d) support ins span x l _ winner
  intro y hy out b hb inside
  by_cases h : b ∈ l
  · exact h
  obtain ⟨ny,p⟩ := paths y b hb (fun e => h (e.symm ▸ hy))
  have eq := localize c block (fun z => z ∈ l) ideal grouped (ins y b hb) ny p h hy
  exact (out (eq.symm.trans inside)).elim

/-- A path entering a prefix must cross on a new edge. -/
theorem cross (c : Core P F B S) (U : Mask α)
    (ideal : ∀ a b, P a b → U b → U a)
    {x y : α} (h : Path P F x y) (late : ¬ U x) (early : U y) :
    ∃ a b, Path P F x a ∧ F a b ∧ ¬ U a ∧ U b := by
  induction h with
  | old p => exact (late (ideal _ _ p early)).elim
  | @newEdge a b f => exact ⟨a,b,.old (c.refl a),f,late,early⟩
  | @join a b d l _ il ir =>
    by_cases u : U b
    · exact il late u
    obtain ⟨v,w,p,f,n,e⟩ := ir u early
    exact ⟨v,w,.join l p,f,n,e⟩

/-- The first reachable core target t is a cocircuit minimum if it
precedes the source. The two prefix ideals stop before and after t. -/
theorem minimum (c : Core P F B S) (M : Rank α) (s t : α) (l : List α)
    (ideal : ∀ a b, P a b → b ∈ l → a ∈ l)
    (closed : ∀ a b, P a b → b = t ∨ b ∈ l → a = t ∨ a ∈ l)
    (late : ¬ (s = t ∨ s ∈ l)) (reach : Path P F s t)
    (first : ∀ b, S b → ¬ B b → Path P F s b → b ∉ l)
    (fund : ∀ a b, F a b →
      M.r (fun x => B x ∧ x ≠ a) < M.r (add b (fun x => B x ∧ x ≠ a)))
    (arcs : ∀ a y, B a →
      M.r (fun x => B x ∧ x ≠ a) < M.r (add y (fun x => B x ∧ x ≠ a)) →
      Path P F a y) :
    takeItem M allItems t l := by
  obtain ⟨a,b,p,f,n,e⟩ := cross c (fun x => x = t ∨ x ∈ l) closed reach late (.inl rfl)
  obtain ⟨ba,_,nb,sb⟩ := c.ends a b f
  have eq : b = t := e.resolve_right (first b sb nb (.join p (.newEdge f)))
  subst b
  refine ⟨trivial, ImprovingCuts.close M _ t l (fund a t f) ?_⟩
  intro y hy
  apply Nat.le_of_not_gt
  intro inc
  obtain ⟨v,w,q,g,_,hw⟩ := cross c (fun z => z ∈ l) ideal (arcs a y ba inc)
    (fun z => n (.inr z)) hy
  obtain ⟨_,_,nw,sw⟩ := c.ends v w g
  exact first w sw nw (.join p (.join q (.newEdge g))) hw

end LinearMatroid.ConeSplit
