import LinearMatroid.TableRounds

/-! The graph of consistent binary side choices. Priorities are encoded
by natural indices only in the proof. A walk can change any coordinate
which has not yet been deleted. -/
namespace LinearMatroid.SplitForest
open TableRounds
variable {α : Type} {v : α → Nat → Bool} {m k : Nat}

def validSide (v : α → Nat → Bool) (m : Nat) (u : Nat → Bool) :=
  ∀ i < m, ∀ j < m, ∃ z, v z i = u i ∧ v z j = u j

inductive Walk (v : α → Nat → Bool) (m k : Nat) (a : Nat → Bool) :
    (Nat → Bool) → Prop where
  | start : validSide v m a → Walk v m k a a
  | step {u w} (path : Walk v m k a u) (ok : validSide v m w)
      (move : ∃ i, k ≤ i ∧ i < m ∧ ∀ j < m, j ≠ i → u j = w j) :
      Walk v m k a w
  | same {u w} (path : Walk v m k a u) (eq : ∀ j < m, u j = w j) :
      Walk v m k a w

theorem fixed {a b : Nat → Bool} (h : Walk v m k a b) :
    ∀ j < m, j < k → a j = b j := by
  induction h with
  | start => exact fun _ _ _ => rfl
  | step _ _ move ih =>
    obtain ⟨i,hi,_,e⟩ := move
    exact fun j hj l => (ih j hj l).trans (e j hj (by omega))
  | same _ e ih => exact fun j hj l => (ih j hj l).trans (e j hj)

def mixed (v : α → Nat → Bool) (x y : α) (pos : Nat → Nat) (t i : Nat) :=
  if pos i < t then v y i else v x i

/-- List the sides containing x in inclusion order, smaller first.
Distinct unoriented splits have distinct x-sides. -/
structure Schedule (v : α → Nat → Bool) (m : Nat) (x : α) (pos : Nat → Nat) : Prop where
  bound : ∀ i < m, pos i < m
  unique : ∀ i < m, ∀ j < m, pos i = pos j → i = j
  order : ∀ i < m, ∀ j < m, (∀ z, v z i = v x i → v z j = v x j) → pos i ≤ pos j

variable {x y : α} {pos : Nat → Nat}

theorem intermediate (s : Schedule v m x pos) (y : α) (t : Nat) :
    validSide v m (mixed v x y pos t) := by
  have both (i : Nat) (hi : i < m) (j : Nat) (hj : j < m) (l : pos i < pos j) :
      ∃ z, v z i = v y i ∧ v z j = v x j := by
    by_cases e : v x i = v y i
    · exact ⟨x,e,rfl⟩
    apply Classical.byContradiction
    intro no
    have := s.order j hj i hi (by
      intro z hz
      have ne : v z i ≠ v y i := fun h => no ⟨z,h,hz⟩
      cases a : v z i <;> cases b : v x i <;> cases c : v y i <;> grind)
    omega
  intro i hi j hj
  unfold mixed
  split <;> split
  · exact ⟨y,rfl,rfl⟩
  · exact both i hi j hj (by omega)
  · obtain ⟨z,a,b⟩ := both j hj i hi (by omega)
    exact ⟨z,b,a⟩
  · exact ⟨x,rfl,rfl⟩

theorem connected (s : Schedule v m x pos) (agree : ∀ j < m, j < k → v x j = v y j) :
    Walk v m k (v x) (v y) := by
  have path (t : Nat) : Walk v m k (v x) (mixed v x y pos t) := by
    induction t with
    | zero =>
      exact .same (.start (fun _ _ _ _ => ⟨x,rfl,rfl⟩)) (by simp [mixed])
    | succ t ih =>
      by_cases h : ∃ i, i < m ∧ pos i = t ∧ k ≤ i
      · obtain ⟨i,hi,e,l⟩ := h
        refine .step ih (intermediate s y _) ⟨i,l,hi,?_⟩
        intro j hj ne
        have : pos j ≠ t := fun eq => ne (s.unique j hj i hi (eq.trans e.symm))
        unfold mixed
        split <;> split <;> first | rfl | omega
      · apply Walk.same ih
        intro j hj
        unfold mixed
        split <;> split
        · rfl
        · omega
        · exact agree j hj (Nat.lt_of_not_ge (fun ge => h ⟨j,hj,by omega,ge⟩))
        · rfl
  exact .same (path m) (fun j hj => by simp [mixed,s.bound j hj])

theorem split (s : Schedule v m x pos) (hk : k < m) :
    first v x y k ↔ Walk v m k (v x) (v y) ∧ ¬ Walk v m (k+1) (v x) (v y) := by
  constructor
  · intro h
    exact ⟨connected s (fun j _ l => h.2 j l),fun w => h.1 (fixed w k hk (by omega))⟩
  · rintro ⟨w,no⟩
    refine ⟨fun e => no (connected s ?_),fun j l => fixed w j (by omega) l⟩
    intro j hj l
    by_cases eq : j = k
    · exact eq ▸ e
    exact fixed w j hj (by omega)


section Forest
variable {V : Type}

/-- Connectivity after identifying all terminals, given connectivity R
before identification. -/
def marked (R : V → V → Prop) (T : V → Prop) (u : V) := ∃ t, T t ∧ R t u
def wired (R : V → V → Prop) (T : V → Prop) (u w : V) :=
  R u w ∨ (marked R T u ∧ marked R T w)

def link (R : V → V → Prop) (u w a b : V) :=
  R a b ∨ (R a u ∧ R b w) ∨ (R a w ∧ R b u)

/-- The ordinary Kruskal run takes an edge and the wired run skips
it precisely when inserting this edge joins two terminal classes. -/
theorem difference {R : V → V → Prop} (eq : Equivalence R) (T : V → Prop) (u w : V) :
    (¬ R u w) ∧ wired R T u w ↔
      ∃ a b, T a ∧ T b ∧ ¬ R a b ∧ link R u w a b := by
  constructor
  · rintro ⟨ne,old|⟨⟨a,ta,au⟩,⟨b,tb,bw⟩⟩⟩
    · contradiction
    exact ⟨a,b,ta,tb,fun h => ne (eq.trans (eq.symm au) (eq.trans h bw)),
      .inr (.inl ⟨au,bw⟩)⟩
  · rintro ⟨a,b,ta,tb,ne,old|⟨au,bw⟩|⟨aw,bu⟩⟩
    · contradiction
    · exact ⟨fun h => ne (eq.trans au (eq.trans h (eq.symm bw))),
        .inr ⟨⟨a,ta,au⟩,⟨b,tb,bw⟩⟩⟩
    · exact ⟨fun h => ne (eq.trans aw (eq.trans (eq.symm h) (eq.symm bu))),
        .inr ⟨⟨b,tb,bu⟩,⟨a,ta,aw⟩⟩⟩
end Forest

/-- Each terminal charges the first h steps of a shortest path to a
different terminal. Equal directed edges would force equal charges. -/
theorem distinctCharges {V : Type} (dist : V → V → Nat)
    (tri : ∀ a b c, dist a c ≤ dist a b + dist c b)
    (T : V → Prop) (d h : Nat) (half : 2*h ≤ d+1)
    (far : ∀ a b, T a → T b → a ≠ b → d ≤ dist a b)
    {a b u : V} (ta : T a) (tb : T b)
    {i j : Nat} (il : i < h) (jl : j < h)
    (ia : dist a u = i) (jb : dist b u = j) : a = b ∧ i = j := by
  have e : a = b := by
    apply Classical.byContradiction
    intro ne
    have := tri a u b
    have := far a b ta tb ne
    omega
  subst b
  exact ⟨rfl,ia.symm.trans jb⟩

end LinearMatroid.SplitForest
