import LinearMatroid.Cover
import LinearMatroid.ChainClaims

/-! Local orders of hidden entry times from a histogram on visible labels. -/
namespace LinearMatroid.RouteTimes
variable {α : Type}

structure Slack (α : Type) where
  f : Mask α → Int
  pos : ∀ A, 0 ≤ f A
  sub : ∀ A B, f (fun z => A z ∧ B z) + f (fun z => A z ∨ B z) ≤ f A + f B
  full : f (fun _ => True) = 0

variable (s : Slack α) (V : Mask α)

def req (x z : α) := V z ∧ ∀ S, s.f S = 0 → S x → S z

theorem closed {A B : Mask α} (a : s.f A = 0) (b : s.f B = 0) :
    s.f (fun z => A z ∧ B z) = 0 ∧ s.f (fun z => A z ∨ B z) = 0 := by
  have := s.sub A B
  have := s.pos (fun z => A z ∧ B z)
  have := s.pos (fun z => A z ∨ B z)
  omega

theorem smallest (x : α) (xs : List α) :
    ∃ A, s.f A = 0 ∧ A x ∧ ∀ z ∈ xs, V z → A z → req s V x z := by
  induction xs with
  | nil => exact ⟨_,s.full,trivial,by simp⟩
  | cons z xs ih =>
    obtain ⟨A,a,ax,h⟩ := ih
    by_cases r : ∀ S, s.f S = 0 → S x → S z
    · exact ⟨A,a,ax,by simp only [List.forall_mem_cons]; exact ⟨fun v _ => ⟨v,r⟩,h⟩⟩
    obtain ⟨S,b,sx,nz⟩ : ∃ S, s.f S = 0 ∧ S x ∧ ¬ S z := by
      apply Classical.byContradiction
      intro no
      exact r fun S b sx => Classical.byContradiction fun nz => no ⟨S,b,sx,nz⟩
    refine ⟨_,(closed s a b).1,⟨ax,sx⟩,?_⟩
    intro u m v au
    rcases List.mem_cons.mp m with eq|m
    · subst u; exact False.elim (nz au.2)
    · exact h u m v au.1

structure Clock (t : α → Nat) : Prop where
  tight : ∀ i, s.f (fun z => t z ≤ i) = 0
  greatest : ∀ i A, s.f A = 0 → (∀ z, V z → (A z ↔ t z ≤ i)) → ∀ z, A z → t z ≤ i
  positive : ∀ x, V x → 0 < t x
  strict : ∀ x y, V x → V y → t x = t y → x = y

variable {s V} {t : α → Nat}

theorem entry (c : Clock s V t) (xs : List α) (full : ∀ z, z ∈ xs) (x : α) (i : Nat) :
    t x ≤ i ↔ ∀ z, req s V x z → t z ≤ i := by
  constructor
  · exact fun h z r => r.2 _ (c.tight i) h
  · intro h
    obtain ⟨A,a,ax,g⟩ := smallest s V x xs
    refine c.greatest i _ (closed s a (c.tight i)).2 ?_ x (.inl ax)
    intro z v
    exact ⟨fun u => u.elim (fun az => h z (g z (full z) v az)) id, Or.inr⟩

def task (s : Slack α) (V : Mask α) (e : α × α) (z : α) :=
  req s V e.1 z ∨ req s V e.2 z

def Last (s : Slack α) (V : Mask α) (t : α → Nat) (e : α × α) (z : α) :=
  task s V e z ∧ ∀ u, task s V e u → t u ≤ t z

theorem localOrder (c : Clock s V t) (xs : List α) (full : ∀ z, z ∈ xs)
    {e : α × α} {z : α} (h : Last s V t e z) :
    t e.1 ≤ t e.2 ↔ req s V e.2 z := by
  constructor
  · intro le
    rcases h.1 with a|b
    · apply Classical.byContradiction
      intro no
      have pos := c.positive z a.1
      have l := (entry c xs full e.1 _).1 (Nat.le_refl _) z a
      have ub : t e.2 ≤ t z - 1 := by
        apply (entry c xs full _ _).2
        intro u r
        have m := h.2 u (.inr r)
        have ne : t u ≠ t z := fun k => no ((c.strict u z r.1 a.1 k) ▸ r)
        omega
      omega
    · exact b
  · intro r
    exact (entry c xs full e.1 _).2 fun u a =>
      Nat.le_trans (h.2 u (.inl a)) ((entry c xs full e.2 _).1 (Nat.le_refl _) z r)

theorem decode (c : Clock s V t) {u : α → Nat} (d : Clock s V u)
    (xs : List α) (full : ∀ z, z ∈ xs) (rows : List (α × α)) (f g : α × α → α)
    (best : ∀ e ∈ rows, Last s V t e (f e)) (other : ∀ e ∈ rows, Last s V u e (g e))
    (same : (rows.flatMap fun e => [g e]).Perm (rows.flatMap fun e => [f e])) :
    ∀ e ∈ rows, t e.1 ≤ t e.2 ↔ u e.1 ≤ u e.2 := by
  have vis {e z} (h : task s V e z) : V z := h.elim And.left And.left
  have eq := ChainClaims.histogram t rows (fun i => [g i]) (fun i => [f i]) (by
    intro i hi ne
    simp only [ChainClaims.price, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, Nat.add_zero]
    have a := best i hi
    have b := other i hi
    exact Nat.lt_of_le_of_ne (a.2 _ b.1) fun h =>
      ne (congrArg (fun z => [z]) (c.strict _ _ (vis b.1) (vis a.1) h))) same
  intro e he
  have k : g e = f e := by simpa using eq e he
  rw [localOrder c xs full (best e he),localOrder d xs full (other e he),k]

end LinearMatroid.RouteTimes
