import LinearMatroid.FrozenScreens

/-! Accounting for overlapping induced subgraphs and inherited frozen
sets. A vertex in a separator may be active in both children. -/
namespace LinearMatroid.ScreenTree

/-- Active sizes, number of small leaves and total active size of
large leaves in a pruned traversal. Unary steps preserve active size. -/
inductive Visit (t : Nat) : Nat → Nat → Nat → Prop where
  | small {s} : s ≤ 2*t → Visit t s 1 0
  | large {s} : 2*t < s → Visit t s 0 s
  | branch {s a b i j x y} : 2*t < s → a < s → b < s → a+b ≤ s+t →
      Visit t a i x → Visit t b j y → Visit t s (i+j) (x+y)

theorem traffic {t s i x : Nat} (p : Visit t s i x) (pos : 0 < t) :
    i ≤ max 1 (s-t) ∧ x ≤ 2*(s-t) := by
  induction p <;> omega

/-- At a binary split, a new fork can be debited only when a
previously unused child receives its first submission. -/
inductive Update : Bool → Bool → Nat → Nat → Prop where
  | none (old : Bool) : Update old old 0 0
  | submit (old : Bool) : Update old true 1 0
  | prior {a b x i} : Update a b x i → Update true true x i
  | split {a b c d : Bool} {x y i j : Nat} :
      Update a b x i → Update c d y j →
      Update (a || c) (b || d) (x+y)
        (i+j+(if b && d && !(a && c) then 1 else 0))

theorem forks {a b : Bool} {x i : Nat} (p : Update a b x i) :
    (a = true → b = true) ∧ i + (if b && !a then 1 else 0) ≤ x := by
  induction p with
  | none => simp
  | submit => simp; split <;> omega
  | prior _ ih => simp; omega
  | @split a b c d x y i j _ _ l r =>
    cases a <;> cases b <;> cases c <;> cases d <;> simp_all <;> omega

/-- For one pair, record failed occurrences and the forks at which
the pair has failed in both child subtrees. h bounds occurrences on
any nested chain. -/
inductive History : Nat → Nat → Nat → Prop where
  | nil (h : Nat) : History h 0 0
  | hit {h n f} : History h n f → History (h+1) (n+1) f
  | split {h n m f g} : History h n f → History h m g →
      History h (n+m) (f+g+(if n > 0 ∧ m > 0 then 1 else 0))

theorem repeats {h n f : Nat} (p : History h n f) : n ≤ (f+1)*h := by
  induction p with
  | nil => omega
  | hit p ih => rw [Nat.mul_succ]; omega
  | split p q l r =>
    split <;> simp only [Nat.add_mul,Nat.one_mul] at * <;> omega

/-- If a fork first appears this pass, at least one of the two
submissions used to create it is in this pass. Its separator has
at most t vertices, so at most t² pairs can branch there. -/
theorem overlap (v t total submitted newForks extra : Nat)
    (volume : total ≤ 2*v) (large : submitted*t ≤ total)
    (charge : newForks ≤ submitted) (pairs : extra ≤ newForks*(t*t)) :
    extra ≤ 2*v*t := by
  rw [← Nat.mul_assoc] at pairs
  exact Nat.le_trans pairs (Nat.mul_le_mul_right t
    (Nat.le_trans (Nat.mul_le_mul_right t charge) (Nat.le_trans large volume)))

end LinearMatroid.ScreenTree
