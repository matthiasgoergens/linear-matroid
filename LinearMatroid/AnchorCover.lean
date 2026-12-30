import LinearMatroid.ChangeCover

/-! Deadlines slide along outside chains. Windows that are too long
must have an endpoint with a missed sample. -/
namespace LinearMatroid.AnchorCover
open ChangeCover

/-- If the prefix of successors of y and the suffix of predecessors
of x are both sampled, their witnesses separate the endpoints. -/
theorem missed (r l a b : Nat) (ordered : a ≤ b) (failure : l < r) :
    ¬ (r ≤ a) ∨ ¬ (b ≤ l) := by omega

/-- Deadlines remain monotone even with ties. At equal keys put a
label clipped by its release just after the key, all others before. -/
def slot (l a : Nat) : Nat := if l = a then 3*a+1 else 3*a-1

theorem tied (l k a b : Nat) (ll : l ≤ k) (aa : a ≤ b) (ok : k ≤ b) :
    slot l a ≤ slot k b := by
  unfold slot
  (repeat' split) <;> omega

theorem window (l r lo hi j : Nat) (left : l ≤ lo) (right : hi ≤ r)
    (p : lo ≤ j) (q : j < hi) :
    l ≤ j ∧ j < r ∧ 3*j+1 < slot l hi := by
  unfold slot
  split <;> omega

/- A chain of t earlier outside vertices ending at x.
Only outside labels inhabit α. -/
variable {α : Type} {P : α → α → Prop}
inductive Reach (P : α → α → Prop) : Nat → α → α → Prop
  | self (x) : Reach P 0 x x
  | step {x y z t} : Reach P t x y → P y z → Reach P (t+1) x z

structure Clock (P : α → α → Prop) (l r : α → Nat) (a : Nat → α → Nat) : Prop where
  release : ∀ t x, l x ≤ a t x
  bound : ∀ t y x, Reach P t y x → r y ≤ a t x
  least : ∀ t x k, l x ≤ k → (∀ y, Reach P t y x → r y ≤ k) → a t x ≤ k

variable {l r : α → Nat} {a : Nat → α → Nat}

theorem before (c : Clock P l r a) (mono : ∀ x y, P x y → l x ≤ l y)
    {x y : α} (p : P y x) (t : Nat) : a t y ≤ a (t+1) x :=
  c.least _ _ _ (Nat.le_trans (mono _ _ p) (c.release _ _))
    (fun _ path => c.bound _ _ _ (.step path p))

theorem first (c : Clock P l r a) (x : α) (ok : l x ≤ r x) : a 0 x = r x := by
  apply Nat.le_antisymm _ (c.bound _ _ _ (.self x))
  apply c.least _ _ _ ok
  intro y path
  cases path
  exact Nat.le_refl _

theorem earlier (c : Clock P l r a) (mono : ∀ x y, P x y → r x ≤ r y)
    (x : α) (t : Nat) : a (t+1) x ≤ a t x := by
  have peel {i : Nat} {y z : α} (p : Reach P (i+1) y z) :
      ∃ u, Reach P i u z ∧ r y ≤ r u := by
    induction i generalizing z with
    | zero =>
      cases p with
      | step q e =>
        cases q
        exact ⟨_,.self _,mono _ _ e⟩
    | succ i ih =>
      cases p with
      | step q e =>
        obtain ⟨u,s,h⟩ := ih q
        exact ⟨u,.step s e,h⟩
  refine c.least _ _ _ (c.release _ _) ?_
  intro y p
  obtain ⟨u,s,h⟩ := peel p
  exact Nat.le_trans h (c.bound _ _ _ s)

theorem finish (c : Clock P l r a) {t : Nat}
    (safe : ∀ y x, Reach P t y x → r y ≤ l x) (x : α) : a t x = l x :=
  Nat.le_antisymm (c.least _ _ _ (Nat.le_refl _) (fun y h => safe y x h)) (c.release _ _)

/-- Sum the clipped windows before testing any threshold. -/
theorem glue (d : Nat → Int) (piece : Nat → Nat → Int) (b : Nat → Nat)
    (step : ∀ t, b (t+1) ≤ b t)
    (localEq : ∀ t j, piece t j = if b (t+1) ≤ j ∧ j < b t then d j else 0)
    (j t : Nat) :
    ((List.range t).map (fun i => piece i j)).sum =
      if b t ≤ j ∧ j < b 0 then d j else 0 := by
  have down (i) : b i ≤ b 0 := by
    induction i with
    | zero => omega
    | succ i ih => exact Nat.le_trans (step _) ih
  induction t with
  | zero => simp; omega
  | succ t ih =>
    rw [List.range_succ,List.map_append,List.sum_append,ih]
    simp only [List.map_singleton,List.sum_singleton,localEq]
    have := step t
    have := down t
    (repeat' split) <;> omega

end LinearMatroid.AnchorCover
