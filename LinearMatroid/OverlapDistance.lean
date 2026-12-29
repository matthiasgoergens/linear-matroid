import LinearMatroid.InversionMatch

/-! Distance under a split with an overlap. Each global loss pays
with a distinct local loss no later in p and no earlier in q. -/
namespace LinearMatroid.OverlapDistance
open InversionMatch
variable {α : Type}

structure Views (α : Type) where
  g : Mask α
  d : Mask α
  c : Mask α
  early : Mask α
  mid : Mask α

def Valid (v : Views α) (H : Rank α) (p : Order α) :=
  (∀ x y, v.early y → p.pos x < p.pos y → v.early x) ∧
  (∀ x, win H p x → v.mid x) ∧
  (∀ x, v.early x → (v.g x ↔ v.d x)) ∧
  (∀ x, ¬ v.early x → (v.g x ↔ v.c x)) ∧
  (∀ x, v.mid x → v.early x → (v.c x ↔ win H p x)) ∧
  (∀ x, v.mid x → ¬ v.early x → (v.d x ↔ win H p x)) ∧
  (∀ x, v.mid x → v.c x → v.d x)

def loss (a b : Mask α) (x : α) := a x ∧ ¬ b x

variable {H : Rank α} {p q : Order α} {u v : Views α}

structure Split (u v : Views α) (H : Rank α) (p q : Order α) : Prop where
  left : Valid u H p
  right : Valid v H q
  shared : u.mid = v.mid
  separated : ∀ x, u.early x ≠ v.early x → u.mid x

def hidden (u v : Views α) (x : α) :=
  loss u.g v.g x ∧ ¬ loss u.d v.d x ∧ ¬ loss u.c v.c x

theorem reverse (s : Split u v H p q) {x : α} (a : hidden u v x) :
    u.early x ∧ ¬v.early x ∧ win H q x ∧ ¬win H p x := by
  obtain ⟨_,_,ue,ul,uc,ud,um⟩ := s.left
  obtain ⟨_,_,ve,vl,vc,vd,vm⟩ := s.right
  have := s.separated x
  have := s.shared
  unfold hidden loss at a
  specialize ue x; specialize ul x; specialize uc x; specialize ud x; specialize um x
  specialize ve x; specialize vl x; specialize vc x; specialize vd x; specialize vm x
  grind

theorem duplicate (s : Split u v H p q) {x y : α} (a : hidden u v x)
    (r : paired H q p x y) : loss u.d v.d y ∧ loss u.c v.c y := by
  obtain ⟨e,l,_⟩ := reverse s a
  obtain ⟨i,j⟩ := inversion r
  have early := s.left.1 y x e j
  have late := mt (s.right.1 x y · i) l
  obtain ⟨w,n⟩ := r.2.1
  have m := s.left.2.1 y w
  have m' := s.shared ▸ m
  have c := (s.left.2.2.2.2.1 y m early).mpr w
  have d := mt (s.right.2.2.2.2.2.1 y m' late).mp n
  exact ⟨⟨s.left.2.2.2.2.2.2 y m c,d⟩,c,mt (s.right.2.2.2.2.2.2 y m') d⟩

def pays (u v : Views α) (a : α × Bool) :=
  if a.2 then loss u.c v.c a.1 else loss u.d v.d a.1

/-- Ordinary losses prefer the deletion copy. A hidden loss uses
the spare contraction copy of its matched label. -/
theorem charge (s : Split u v H p q) :
    ∃ f : α → α × Bool,
    (∀ x, loss u.g v.g x → pays u v (f x) ∧
      p.pos (f x).1 ≤ p.pos x ∧ q.pos x ≤ q.pos (f x).1) ∧
    (∀ x y, loss u.g v.g x → loss u.g v.g y → f x = f y → x = y) := by
  classical
  have aux (x : α) : ∃ y, hidden u v x → paired H q p x y := by
    by_cases a : hidden u v x
    · obtain ⟨_,_,w,n⟩ := reverse s a
      obtain ⟨y,r,_⟩ := matching w n
      exact ⟨y,fun _ => r⟩
    exact ⟨x,fun h => (a h).elim⟩
  let g x := Classical.choose (aux x)
  have h (x : α) : hidden u v x → paired H q p x (g x) := Classical.choose_spec (aux x)
  let f x := if hidden u v x then (g x,true) else (x,decide (¬loss u.d v.d x))
  refine ⟨f,?_,?_⟩
  · intro x a
    by_cases t : hidden u v x
    · have r := h x t
      have b := inversion r
      simpa [f,t,pays] using And.intro (duplicate s t r).2
        (And.intro (Nat.le_of_lt b.2) (Nat.le_of_lt b.1))
    simp [f,t,pays]
    unfold hidden at t
    grind
  · intro x y _ _ eq
    by_cases a : hidden u v x <;> by_cases b : hidden u v y <;> simp [f,a,b] at eq
    · have r := reversePair (h x a)
      have t := reversePair (h y b)
      rw [eq] at r
      exact endpoint r.2.2 t.2.2 r.2.1.2 t.2.1.2
    · have := (duplicate s a (h x a)).1
      grind
    · have := (duplicate s b (h y b)).1
      grind
    · exact eq.1

variable (M : Rank α) (mono : ∀ A B, Sub A B → M.r A ≤ M.r B)
    (L R : Mask α)

def trim (L R T : Mask α) : Mask α := fun z => L z ∨ (¬R z ∧ T z)

theorem stepEq (T : Mask α) (x : α) (h : ¬ L x ∧ ¬ R x) :
    trim L R (add x T) = add x (trim L R T) := by
  funext z; unfold trim add; grind

theorem stopEq (T : Mask α) (x : α) (h : ¬ (¬ L x ∧ ¬ R x)) :
    trim L R (add x T) = trim L R T := by
  funext z; unfold trim add; grind

include mono in
def minor : Rank α where
  r T := M.r (trim L R T) - M.r L
  zero := by rw [show trim L R (fun _ => False) = L by funext z; simp [trim]]; omega
  step x T := by
    by_cases h : ¬ L x ∧ ¬ R x
    · rw [stepEq L R T x h]; have := M.step x (trim L R T); omega
    rw [stopEq L R T x h]; omega
  diminish x T U sub := by
    by_cases h : ¬ L x ∧ ¬ R x
    · rw [stepEq L R T x h,stepEq L R U x h]
      have := mono L (trim L R T) (fun _ a => .inl a)
      have := M.diminish x (trim L R T) (trim L R U)
        (fun z a => a.imp_right (fun b => ⟨b.1,sub z b.2⟩))
      have := M.step x (trim L R T)
      have := M.step x (trim L R U)
      omega
    rw [stopEq L R T x h,stopEq L R U x h]; omega

def take (M : Rank α) (L R : Mask α) (o : Order α) (x : α) :=
  let T := trim L R (fun z => o.pos z < o.pos x)
  (¬ L x ∧ ¬ R x) ∧ M.r T < M.r (add x T)

include mono in
theorem minorWin (o : Order α) (x : α) :
    win (minor M mono L R) o x ↔ take M L R o x := by
  simp only [win,minor,take]
  let T : Mask α := fun z => o.pos z < o.pos x
  by_cases h : ¬ L x ∧ ¬ R x
  · rw [stepEq L R T x h]
    have mon := mono L (trim L R T) (fun _ a => .inl a)
    have st := M.step x (trim L R T)
    simp only [h,T] at mon st ⊢
    simp only [not_false_eq_true,true_and]
    omega
  rw [stopEq L R T x h]; simp only [T,h]; simp

def views (o : Order α) (a : Nat) : Views α where
  g := win M o
  d := take M (fun _ => False) R o
  c := take M L (fun _ => False) o
  early x := o.pos x < a
  mid x := ¬ L x ∧ ¬ R x

include mono in
theorem validViews (o : Order α) (a : Nat)
    (lo : ∀ z, L z → o.pos z < a) (hi : ∀ z, R z → a ≤ o.pos z) :
    Valid (views M L R o a) (minor M mono L R) o := by
  unfold Valid
  simp only [views,minorWin]
  simp only [take,win]
  refine ⟨fun _ _ h e => Nat.lt_trans e h,fun _ h => h.1,?_,?_,?_,?_,?_⟩
  · intro x e
    rw [show trim (fun _ => False) R (fun z => o.pos z < o.pos x) =
      (fun z => o.pos z < o.pos x) by funext z; have := hi z; unfold trim; grind]
    have := hi x
    grind
  · intro x e
    rw [show trim L (fun _ => False) (fun z => o.pos z < o.pos x) =
      (fun z => o.pos z < o.pos x) by funext z; have := lo z; unfold trim; grind]
    have := lo x
    grind
  · intro x m e
    rw [show trim L R (fun z => o.pos z < o.pos x) =
      trim L (fun _ => False) (fun z => o.pos z < o.pos x) by
        funext z; have := hi z; unfold trim; grind]
    grind
  · intro x m e
    rw [show trim L R (fun z => o.pos z < o.pos x) =
      trim (fun _ => False) R (fun z => o.pos z < o.pos x) by
        funext z; have := lo z; have := hi z; unfold trim; grind]
    grind
  · intro x m c
    exact ⟨⟨id,m.2⟩,Rank.smaller (by unfold Sub trim; grind) c.2⟩

include mono in
theorem separatedCuts (a b : Nat)
    (lp : ∀ z, L z → p.pos z < a) (rp : ∀ z, R z → a ≤ p.pos z)
    (lq : ∀ z, L z → q.pos z < b) (rq : ∀ z, R z → b ≤ q.pos z) :
    Split (views M L R p a) (views M L R q b) (minor M mono L R) p q := by
  refine ⟨validViews M mono L R p a lp rp,validViews M mono L R q b lq rq,rfl,?_⟩
  intro x
  simp only [views]
  have := lp x; have := rp x; have := lq x; have := rq x
  grind

end LinearMatroid.OverlapDistance
