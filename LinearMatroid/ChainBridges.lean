import LinearMatroid.DirectExchange

/-! Freeze outsiders away from bridges between two live chain neighbours. -/
namespace LinearMatroid.ChainBridges
open InversionMatch ExchangeCover SwapComponents
variable {α : Type} {R : α → α → Prop} {C W : Mask α} {p q : Order α}

def leP (R : α → α → Prop) (x y : α) := x = y ∨ R x y
def liveAt (R : α → α → Prop) (W : Mask α) (c w : α) :=
  W w ∧ ¬ leP R c w ∧ ¬ leP R w c
def bridge (R : α → α → Prop) (C W : Mask α) (f : α) :=
  ∃ c a b, C c ∧ liveAt R W c a ∧ liveAt R W c b ∧ leP R a f ∧ leP R f b

/-- The public part of a cut, including the downset of frozen labels. -/
def fixedCut (R : α → α → Prop) (C W : Mask α) (x c : α) :=
  R x c ∨ ∃ f b, leP R x f ∧ ¬ bridge R C W f ∧ leP R f b ∧ W b ∧ ¬ leP R c b

def before (R : α → α → Prop) (C W : Mask α) (p : Order α) (x c : α) :=
  fixedCut R C W x c ∨ ∃ b, leP R x b ∧ W b ∧ p.pos b < p.pos c

variable (tr : ∀ a b c, R a b → R b c → R a c)
include tr

theorem down {x y c : α} (xy : R x y) (h : before R C W p y c) :
    before R C W p x c := by
  unfold before fixedCut leP at *
  grind

theorem nested {x c d : α} (hp : respects R p) (cd : R c d)
    (h : before R C W p x c) : before R C W p x d := by
  have := hp _ _ cd
  unfold before fixedCut leP at *
  grind

theorem diagonal (hp : respects R p) (c : α) : ¬ before R C W p c c := by
  unfold before fixedCut leP respects at *
  grind

omit tr in
theorem frozen (hp : respects R p) {x c : α} (hx : ¬ bridge R C W x) :
    before R C W p x c ↔ fixedCut R C W x c := by
  refine ⟨?_,Or.inl⟩
  rintro (h | ⟨b,xb,wb,bc⟩)
  · exact h
  · exact Or.inr ⟨x,b,Or.inl rfl,hx,xb,wb,by unfold leP; unfold respects at hp; grind⟩

theorem preserve (hp : respects R p) {x c : α} (cc : C c) (wx : W x) :
    before R C W p x c ↔ p.pos x < p.pos c := by
  refine ⟨?_,fun h => Or.inr ⟨x,Or.inl rfl,wx,h⟩⟩
  rintro ((h | ⟨f,b,xf,nf,fb,wb,cb⟩) | ⟨b,xb,_,bc⟩)
  · exact hp _ _ h
  · apply Classical.byContradiction
    intro h
    apply nf
    refine ⟨c,x,b,cc,⟨wx,?_,?_⟩,⟨wb,cb,?_⟩,xf,fb⟩ <;>
      unfold leP respects at * <;> grind
  · unfold leP respects at *
    grind

/-- Clip the real slot using just public bounds. -/
def clip (R : α → α → Prop) (C W : Mask α) (p : Order α) (x c : α) :=
  fixedCut R C W x c ∨ (p.pos x < p.pos c ∧
    ∀ y, leP R y x → ¬ bridge R C W y → fixedCut R C W y c)

theorem clipDown (hp : respects R p) {x y c : α} (xy : R x y)
    (h : clip R C W p y c) : clip R C W p x c := by
  have := hp _ _ xy
  unfold clip fixedCut leP at *
  grind

theorem clipNested (hp : respects R p) {x c d : α} (cd : R c d)
    (h : clip R C W p x c) : clip R C W p x d := by
  have := hp _ _ cd
  unfold clip fixedCut leP at *
  grind

theorem clipDiagonal (hp : respects R p) (c : α) : ¬ clip R C W p c c := by
  rintro (h | h)
  · exact diagonal tr hp c (Or.inl h)
  · exact Nat.lt_irrefl _ h.1

omit tr in
theorem clipFrozen {x c : α} (hx : ¬ bridge R C W x) :
    clip R C W p x c ↔ fixedCut R C W x c := by
  exact ⟨fun h => h.elim id (fun u => u.2 x (Or.inl rfl) hx),Or.inl⟩

theorem clipPreserve (hp : respects R p) {x c : α} (cc : C c) (wx : W x) :
    clip R C W p x c ↔ p.pos x < p.pos c := by
  have e := preserve tr hp cc wx
  refine ⟨fun h => h.elim (fun f => e.mp (Or.inl f)) And.left, ?_⟩
  intro h
  refine Or.inr ⟨h,?_⟩
  intro y yx fy
  apply (frozen hp fy).mp
  exact Or.inr ⟨x,yx,wx,h⟩

theorem correct {M : Rank α} (hp : respects R p) (hq : respects R q)
    (covers : ∀ c x, C c → edge M R c x → W x)
    (cuts : ∀ x c, C c → (q.pos x < q.pos c ↔ clip R C W p x c))
    {c : α} (cc : C c) : win M p c ↔ win M q c := by
  have eq (x : α) (e : edge M R c x) :=
    (cuts x c cc).trans (clipPreserve tr hp cc (covers c x cc e))
  constructor
  · intro a
    apply Classical.byContradiction
    intro b
    obtain ⟨x,_,_,e,u,v⟩ := DirectExchange.opposite hp hq a b
    exact Nat.lt_asymm u ((eq x e).mp v)
  · intro a
    apply Classical.byContradiction
    intro b
    obtain ⟨x,_,_,e,u,v⟩ := DirectExchange.opposite hq hp a b
    exact Nat.lt_asymm u ((eq x e).mpr v)

end LinearMatroid.ChainBridges
