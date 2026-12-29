import LinearMatroid.SplitWidth

/-! When circuit witnesses force every scaled pilot to equal restriction. -/
namespace LinearMatroid.PilotRigidity
open SplitWidth
variable {α β : Type}

def one (x : α) : Mask α := fun y => y = x
def empty : Mask α := fun _ => False
def onList (xs : List α) : Mask α := fun y => y ∈ xs

/-- c is the entire objective, f is the sum of its visible terms. -/
structure Model (α β : Type) where
  r : Mask α → Int
  c : Mask α → Mask β → Int
  f : Mask α → Mask β → Int
  opt : ∀ X, Opt (c X) (r X)
  joint : ∀ X Y a b, c (meet X Y) (meet a b) + c (join X Y) (join a b) ≤ c X a + c Y b
  pos : ∀ X a, 0 ≤ f X a
  nil : ∀ a, f empty a = 0
  sub : ∀ X Y a, f (meet X Y) a + f (join X Y) a ≤ f X a + f Y a
  hidden : ∀ X a b, f X (meet a b) + f X (join a b) ≤ f X a + f X b
  anti : ∀ X a b, le a b → f X b ≤ f X a

variable (M : Model α β)

/-- At a circuit meeting the block of x only at x, removing x changes
the joint cost by its singleton term and does not change rank. -/
def Isolated (x : α) (C : Mask α) : Prop :=
  ∃ D, M.r D = M.r C ∧ ∀ a, M.c C a = M.c D a + M.f (one x) a

def Free (x : α) (C : Mask α) :=
  ∃ a, M.c C a = M.r C ∧ M.f (one x) a = 0

theorem circuit (x : α) (C : Mask α) (h : Isolated M x C) : Free M x C := by
  obtain ⟨D,rank,drop⟩ := h
  obtain ⟨a,eq⟩ := (M.opt C).1
  have := (M.opt D).2 a
  have := M.pos (one x) a
  exact ⟨a,eq,by have := drop a; omega⟩

/-- Intersect any two witnesses tight at the same modular lower bound. -/
theorem intersect (x : α) (p : Mask α → Int)
    (low : ∀ X, p X ≤ M.r X)
    (modu : ∀ X Y, p (meet X Y) + p (join X Y) = p X + p Y)
    (X Y : Mask α) (hx : Free M x X ∧ M.r X = p X)
    (hy : Free M x Y ∧ M.r Y = p Y) :
    Free M x (meet X Y) ∧ M.r (meet X Y) = p (meet X Y) := by
  obtain ⟨⟨a,ea,fa⟩,tx⟩ := hx
  obtain ⟨⟨b,eb,fb⟩,ty⟩ := hy
  have := M.joint X Y a b
  have := (M.opt (meet X Y)).2 (meet a b)
  have := (M.opt (join X Y)).2 (join a b)
  have := low (meet X Y)
  have := low (join X Y)
  have := modu X Y
  refine ⟨⟨meet a b,by omega,?_⟩,by omega⟩
  have := M.hidden (one x) a b
  have := M.pos (one x) (meet a b)
  have := M.pos (one x) (join a b)
  omega

def cuts (C : Mask α) : List (Mask α) → Mask α
  | [] => C
  | D :: ds => meet D (cuts C ds)

theorem singleton (x : α) (p : Mask α → Int)
    (low : ∀ X, p X ≤ M.r X)
    (modu : ∀ X Y, p (meet X Y) + p (join X Y) = p X + p Y)
    (C : Mask α) (ds : List (Mask α)) (eq : cuts C ds = one x)
    (all : ∀ D ∈ C :: ds, Isolated M x D ∧ M.r D = p D) : Free M x (one x) := by
  suffices Free M x (cuts C ds) ∧ M.r (cuts C ds) = p (cuts C ds) by
    rw [← eq]; exact this.1
  clear eq
  induction ds with
  | nil =>
    have h := all C (by simp)
    exact ⟨circuit M x C h.1,h.2⟩
  | cons D ds ih =>
    have h := all D (by simp)
    exact intersect M x p low modu D (cuts C ds) ⟨circuit M x D h.1,h.2⟩
      (ih (by intro E e; apply all; simp at e ⊢; grind))

/-- Collect singleton witnesses at a common minimiser for the entire input. -/
theorem collect (xs : List α) (X : Mask α) (inc : le (onList xs) X)
    (free : ∀ x ∈ xs, Free M x (one x)) :
    ∃ a, M.c X a = M.r X ∧ M.f (onList xs) a = 0 := by
  induction xs with
  | nil =>
    obtain ⟨a,e⟩ := (M.opt X).1
    exact ⟨a,e,by rw [show onList ([] : List α) = empty by funext i; simp [onList,empty]]
                  exact M.nil a⟩
  | cons x xs ih =>
    obtain ⟨a,e,q⟩ := ih (fun i h => inc i (List.mem_cons_of_mem x h))
      (fun i h => free i (by simp [h]))
    obtain ⟨b,v,w⟩ := free x (by simp)
    have s : le (one x) X := by
      intro i h; change i = x at h; subst i; exact inc x (by simp [onList])
    have j := M.joint X (one x) a b
    rw [show meet X (one x) = one x by funext i; exact propext ⟨fun h => h.2, fun h => ⟨s i h,h⟩⟩,
        show join X (one x) = X by funext i; exact propext ⟨fun h => h.elim id (s i),fun h => .inl h⟩] at j
    have := (M.opt (one x)).2 (meet a b)
    have := (M.opt X).2 (join a b)
    refine ⟨join a b,by omega,?_⟩
    rw [show onList (x::xs) = join (one x) (onList xs) by funext i; simp [onList,join,one]]
    have := M.anti (onList xs) a (join a b) (fun _ h => .inl h)
    have := M.anti (one x) b (join a b) (fun _ h => .inr h)
    have := M.sub (one x) (onList xs) (join a b)
    have := M.pos (meet (one x) (onList xs)) (join a b)
    have := M.pos (join (one x) (onList xs)) (join a b)
    omega

/-- Any increase of the objective that vanishes when all local costs
are zero leaves the projected rank unchanged. -/
theorem rigid (xs : List α) (free : ∀ x ∈ xs, Free M x (one x))
    (pilot : Mask β → Int)
    (up : ∀ a, M.c (onList xs) a ≤ pilot a)
    (same : ∀ a, M.f (onList xs) a = 0 → pilot a = M.c (onList xs) a) :
    Opt pilot (M.r (onList xs)) := by
  obtain ⟨a,e,h⟩ := collect M xs (onList xs) (fun _ u => u) free
  exact ⟨⟨a,(same a h).trans e⟩,fun b => Int.le_trans ((M.opt _).2 b) (up b)⟩

end LinearMatroid.PilotRigidity
