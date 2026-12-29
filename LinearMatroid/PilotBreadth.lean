import LinearMatroid.Cover

/-! Compress traces of layer closures, and lift their generators through minors. -/
namespace LinearMatroid.PilotBreadth
variable {α : Type} {f g : Mask α → Nat}

def DR (f : Mask α → Nat) := ∀ x A B, Sub A B →
  f (add x B) + f A ≤ f (add x A) + f B

def join (A B : Mask α) : Mask α := fun x => A x ∨ B x

/-- A lower envelope of translates, with offsets written on opposite sides
to allow negative constants. Each active translate is also an upper bound. -/
def Envelope (f g : Mask α → Nat) := ∀ A, ∃ D a b,
  g A + a = f (join A D) + b ∧ ∀ B, g B + a ≤ f (join B D) + b

theorem liftGain (dr : DR f) (env : Envelope f g) (x : α) (A : Mask α)
    (gain : g A < g (add x A)) : f A < f (add x A) := by
  obtain ⟨D,a,b,eq,ub⟩ := env A
  have u := ub (add x A)
  rw [show join (add x A) D = add x (join A D) by
    funext y; simp [join,add,or_assoc]] at u
  have := dr x A (join A D) (fun _ h => .inl h)
  omega

def extend (T : Mask α) (s : List α) : Mask α := fun x => x ∈ s ∨ T x

/-- Read generators from right to left. -/
def Grows (f : Mask α → Nat) (T : Mask α) : List α → Prop
  | [] => True
  | x :: s => Grows f T s ∧ f (extend T s) < f (extend T (x :: s))

theorem consEq (T : Mask α) (x : α) (s : List α) :
    extend T (x :: s) = add x (extend T s) := by
  funext y; simp [extend,add,or_assoc]

theorem throughMinor (dr : DR f) (env : Envelope f g) (T : Mask α)
    (s : List α) (h : Grows g T s) : Grows f T s := by
  induction s with
  | nil => trivial
  | cons x s ih =>
    have p := h.2
    rw [consEq] at p
    exact ⟨ih h.1, by rw [consEq]; exact liftGain dr env x _ p⟩

/-- Earlier generators suffice as context for all later layers. -/
theorem stitch (dr : DR f) (A T : Mask α) (s t : List α)
    (sub : Sub (extend A t) T) (hs : Grows f T s) (ht : Grows f A t) :
    Grows f A (s ++ t) := by
  induction s with
  | nil => exact ht
  | cons x s ih =>
    refine ⟨ih hs.1, ?_⟩
    have p := hs.2
    rw [consEq] at p
    rw [consEq]
    have u := dr x (extend A (s ++ t)) (extend T s) (by
      intro y h
      rcases h with h|h
      · rcases List.mem_append.mp h with h|h
        · exact .inl h
        · exact .inr (sub y (.inl h))
      · exact .inr (sub y (.inr h)))
    change f (extend A (s ++ t)) < f (add x (extend A (s ++ t)))
    omega

/-- Greedily retain a generating sublist of a trace. -/
theorem generate (mono : ∀ A B, Sub A B → f A ≤ f B) (dr : DR f)
    (T : Mask α) (l : List α) :
    ∃ s, s.Sublist l ∧ Grows f T s ∧ f (extend T s) = f (extend T l) := by
  induction l with
  | nil => exact ⟨[], .slnil, trivial, rfl⟩
  | cons x l ih =>
    obtain ⟨s,sub,good,eq⟩ := ih
    have inc : Sub (extend T s) (extend T l) :=
      fun _ h => Or.imp_left (fun m => sub.subset m) h
    have u := dr x _ _ inc
    have v := mono (add x (extend T s)) (add x (extend T l))
      (fun y h => Or.imp_right (inc y) h)
    have w := mono (extend T s) (add x (extend T s)) (fun _ h => .inr h)
    by_cases p : f (extend T s) < f (add x (extend T s))
    · exact ⟨x::s,sub.cons_cons x,⟨good,by rw [consEq]; exact p⟩,by
        rw [consEq,consEq]; omega⟩
    · exact ⟨s,sub.cons x,good,by rw [consEq]; omega⟩

end LinearMatroid.PilotBreadth
