import LinearMatroid.DirectExchange

/-! Freeze outsiders away from bridges between two live chain neighbours. -/
namespace LinearMatroid.ChainBridges
open InversionMatch ExchangeCover SwapComponents
variable {α : Type} {R : α → α → Prop} {C : Mask α} {W : α → α → Prop} {p q : Order α}

def leP (R : α → α → Prop) (x y : α) := x = y ∨ R x y
def bridge (R : α → α → Prop) (C : Mask α) (W : α → α → Prop) (f : α) :=
  ∃ e d a b, C e ∧ C d ∧ leP R d e ∧ W e a ∧ W d b ∧ leP R a f ∧ leP R f b

/-- The public part of a cut, including the downset of frozen labels. -/
def fixedCut (R : α → α → Prop) (C : Mask α) (W : α → α → Prop) (x c : α) :=
  R x c ∨ ∃ f b d, leP R x f ∧ ¬ bridge R C W f ∧ leP R f b ∧
    C d ∧ leP R d c ∧ W d b ∧ ¬ leP R d b

variable (tr : ∀ a b c, R a b → R b c → R a c)
include tr

/-- Clip the real slot using just public bounds. -/
def clip (R : α → α → Prop) (C : Mask α) (W : α → α → Prop) (p : Order α) (x c : α) :=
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
  · unfold fixedCut leP respects at *; grind
  · exact Nat.lt_irrefl _ h.1

omit tr in
theorem clipFrozen {x c : α} (hx : ¬ bridge R C W x) :
    clip R C W p x c ↔ fixedCut R C W x c := by
  exact ⟨fun h => h.elim id (fun u => u.2 x (Or.inl rfl) hx),Or.inl⟩

omit tr in
theorem clipPreserve (hp : respects R p) {x c : α} (cc : C c) (wx : W c x) :
    clip R C W p x c ↔ p.pos x < p.pos c := by
  constructor
  · rintro ((h | ⟨f,b,d,xf,nf,fb,cd,dc,wb,_⟩) | h)
    · exact hp _ _ h
    · exact False.elim (nf ⟨c,d,x,b,cc,cd,dc,wx,wb,xf,fb⟩)
    · exact h.1
  · intro h
    refine Or.inr ⟨h,?_⟩
    intro y yx fy
    exact Or.inr ⟨y,x,c,Or.inl rfl,fy,yx,cc,Or.inl rfl,wx,by
      unfold leP; unfold respects at hp; grind⟩

omit tr in
/-- The two orientations of the extreme edges force different slots. -/
theorem forced {a b d e f : α} (hp : respects R p) (hq : respects R q)
    (af : leP R a f) (fb : leP R f b) (de : leP R d e)
    (late : p.pos e < p.pos a) (early : q.pos b < q.pos d) :
    p.pos e < p.pos f ∧ q.pos f < q.pos e := by
  unfold leP respects at *
  grind

omit tr in
theorem correct {M : Rank α} (hp : respects R p) (hq : respects R q)
    (covers : ∀ c x, C c → edge M R c x → W c x)
    (cuts : ∀ x c, C c → (q.pos x < q.pos c ↔ clip R C W p x c))
    {c : α} (cc : C c) : win M p c ↔ win M q c := by
  have eq (x : α) (e : edge M R c x) :=
    (cuts x c cc).trans (clipPreserve hp cc (covers c x cc e))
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
