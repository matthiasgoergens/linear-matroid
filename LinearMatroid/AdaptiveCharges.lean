import LinearMatroid.TreeCharges

/-! Transport a certificate to new rows, allowing many rows to use one
representative. The slot identities and hence the price stay fixed. -/
namespace LinearMatroid.AdaptiveCharges
open Classical InversionMatch SwapComponents ExchangeCover ExchangeSaturation SelfWitness
  TwoSuspects TreeCharges WitnessCut
noncomputable section
variable {α : Type} {M : Rank α} {p q : Order α} {P F : α → α → Prop}

/-- Replace each leaf by the fibre over it. Unused leaves do no harm. -/
def fibres (L : Levels α) (f : α → α) : Levels α where
  top := L.top + 1
  near k x z := match k with
    | 0 => x = z
    | i+1 => L.near i (f x) (f z)
  self k x := by cases k with
    | zero => exact rfl
    | succ i => exact L.self i (f x)
  swap k x z h := by cases k with
    | zero => exact Eq.symm h
    | succ i => exact L.swap i _ _ h
  join k x z v h g := by cases k with
    | zero => exact Eq.trans h g
    | succ i => exact L.join i _ _ _ h g
  grow i j x z le h := by
    cases i with
    | zero =>
      change x = z at h
      subst z
      cases j with
      | zero => exact rfl
      | succ j => exact L.self j _
    | succ i =>
      cases j with
      | zero => omega
      | succ j => exact L.grow i j _ _ (by omega) h
  base _ _ h := h

/-- Each slot pays for a single label over one eligible block. -/
structure Plan (S : Mask α) (N A : α → α → Prop) (b : Nat) where
  L : Levels α
  col : Fin b → α
  block : Fin b → Mask α
  level : Fin b → Nat
  bound : ∀ i, level i ≤ L.top
  same : ∀ i x z, block i x → block i z → L.near (level i) x z
  eligible : ∀ i x u, block i x → S u → L.near (level i) x u → A u (col i)
  cover : ∀ x y, S x → N x y → ∃ i, col i = y ∧ block i x

variable {S W : Mask α} {N A R : α → α → Prop} {b : Nat}

/-- Pull every paid block back to its inverse image, possibly empty. -/
def pull (t : Plan S N A b) (f : α → α)
    (image : ∀ x, W x → S (f x))
    (less : ∀ x y, W x → R x y → N (f x) y)
    (more : ∀ x y, W x → A (f x) y → A x y) : Plan W R A b where
  L := fibres t.L f
  col := t.col
  block i x := t.block i (f x)
  level i := t.level i + 1
  bound i := Nat.succ_le_succ (t.bound i)
  same i _ _ v w := t.same i _ _ v w
  eligible i _ u a w l := more u _ w (t.eligible i _ _ a (image u w) l)
  cover x y w r := t.cover _ _ (image x w) (less x y w r)

theorem mistakes (h : Setup M p q P F) (t : Plan S N A b)
    (hits : ∀ x y, S x → hit M p q P F x y → N x y)
    (mono : ∀ x i j, F i j → A x i → A x j)
    (pos : ∀ x y, S x → hit M p q P F x y → A x y)
    (sound : ∀ x y, S x → ¬win M p y → edge M P x y → pre q x y → A x y → F x y)
    (xs : List α) (nd : xs.Nodup) :
    count xs (fun x => S x ∧ Loss M p q x) ≤ b := by
  obtain ⟨D,ex,g,uniq⟩ := tree h S t.L A mono pos sound
  let U := fun x => S x ∧ Loss M p q x
  let E := fun x i => D x (t.col i) ∧ t.block i x
  have slot (x : α) (u : U x) : ∃ i, E x i := by
    obtain ⟨y,d⟩ := ex x u.1 u.2
    obtain ⟨i,rfl,l⟩ := t.cover x y u.1 (hits x y u.1 (g x y d).2)
    exact ⟨i,d,l⟩
  have inj (x z : α) (i : Fin b) (a : E x i) (d : E z i) : x = z := by
    exact uniq _ _ _ _ a.1 d.1 (t.bound i) (t.same i x z a.2 d.2)
      (fun v sv l => t.eligible i x v a.2 sv l)
  suffices ∃ l : List (Fin b), l.Nodup ∧ l.length = count xs U ∧
      ∀ i ∈ l, ∃ x ∈ xs, E x i by
    obtain ⟨l,d,e,_⟩ := this
    change count xs U ≤ b
    rw [← e]
    simpa using d.length_le_of_subset (show l ⊆ List.finRange b from fun _ _ => by simp)
  induction xs with
  | nil => exact ⟨[],by simp [count]⟩
  | cons x xs ih =>
    obtain ⟨nx,d⟩ := List.nodup_cons.mp nd
    obtain ⟨l,dl,e,old⟩ := ih d
    by_cases u : U x
    · obtain ⟨i,a⟩ := slot x u
      refine ⟨i::l,List.nodup_cons.mpr ⟨?_,dl⟩,by simp [count,u,e],?_⟩
      · intro m
        obtain ⟨z,j,g⟩ := old _ m
        exact nx (inj z x i g a ▸ j)
      · intro v hv
        rcases List.mem_cons.mp hv with rfl|m
        · exact ⟨x,by simp,a⟩
        · obtain ⟨z,j,g⟩ := old _ m
          exact ⟨z,by simp [j],g⟩
    · refine ⟨l,dl,by simp [count,u,e],?_⟩
      intro v hv
      obtain ⟨z,j,g⟩ := old _ hv
      exact ⟨z,by simp [j],g⟩

/-- A truncated selection. Every omitted candidate has b strictly
better distinct candidates. The selected list may contain one extra
sentinel for detecting overflow. -/
def Front (C D : Mask α) (lt : α → α → Prop) (b : Nat) :=
  ∀ v, C v → ¬ D v → ∃ l : List α, l.Nodup ∧ b ≤ l.length ∧
    ∀ w ∈ l, C w ∧ D w ∧ lt w v

def Small (C : Mask α) (b : Nat) :=
  ∀ l : List α, l.Nodup → (∀ v ∈ l, C v) → l.length ≤ b

/-- Treat untested forecast hits as present and untested surprises
as absent. Test one extra positive surprise for overflow. -/
def report (q : Order α) (C G cheap dear : Mask α) (r : α) : Mask α :=
  fun y => C y ∧ ((G y ∧ ¬ dear y) ∨ ((G y ∨ cheap y) ∧ pre q r y))

def ok (q : Order α) (C G cheap : Mask α) (r : α) (b : Nat) :=
  Small (fun y => C y ∧ ¬G y ∧ cheap y ∧ pre q r y) b

theorem safe {C G cheap dear : Mask α} {r : α}
    (front : Front (fun y => C y ∧ ¬G y) cheap (fun i j => q.pos i < q.pos j) (b+1))
    (pass : ok q C G cheap r b) :
    Sub (cap C (pre q r)) (report q C G cheap dear r) := by
  intro y u
  refine ⟨u.1,Or.inr ⟨?_,u.2⟩⟩
  by_cases g : G y
  · exact Or.inl g
  refine Or.inr (Classical.byContradiction fun e => ?_)
  obtain ⟨l,nd,n,w⟩ := front y ⟨u.1,g⟩ e
  have h := pass l nd (fun i m => by
    obtain ⟨a,d,t⟩ := w i m
    exact ⟨a.1,a.2,d,Nat.lt_trans t u.2⟩)
  omega

/-- A forecast accurate at the unknown benchmark cutoff x is enough,
even when the rounded cutoff r has many more false positives. -/
theorem rounded {C G cheap dear : Mask α} {r x : α}
    (front : Front (cap C G) dear (fun i j => q.pos j < q.pos i) (b+1))
    (le : q.pos r ≤ q.pos x)
    (extra : Small (fun y => C y ∧ ¬G y ∧ pre q x y) b)
    (missing : Small (fun y => C y ∧ G y ∧ ¬ pre q x y) b) :
    ok q C G cheap r b ∧ Sub (report q C G cheap dear r) (cap C (pre q x)) := by
  constructor
  · intro l nd w
    apply extra l nd
    intro y m
    obtain ⟨a,g,_,t⟩ := w y m
    exact ⟨a,g,Nat.lt_of_lt_of_le t le⟩
  intro y u
  refine ⟨u.1,?_⟩
  rcases u.2 with g|w
  · apply Classical.byContradiction
    intro e
    obtain ⟨l,nd,n,w⟩ := front y ⟨u.1,g.1⟩ g.2
    have h := missing l nd (fun i m => by
      obtain ⟨a,_,t⟩ := w i m
      exact ⟨a.1,a.2,fun z => e (Nat.lt_trans t z)⟩)
    omega
  · exact Nat.lt_of_lt_of_le w.2 le

end
end LinearMatroid.AdaptiveCharges
