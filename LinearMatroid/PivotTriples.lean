import LinearMatroid.PivotEndpoints

/-! Cancel two certified columns at once. -/
namespace LinearMatroid.PivotTriples
open Classical
variable {α : Type}

/-- Three released rows give room to extend the two columns to a
hyperplane even when the columns are parallel in the contraction. -/
theorem room (M : Rank α) (A : Mask α) (u v : α) :
    M.r (add v (add u A)) < M.r A + 3 := by
  have := M.step u A
  have := M.step v (add u A)
  omega

/-- The minimum outside the extended hyperplane also escapes
the rows held fixed, and cannot be either of the two columns. -/
theorem escape (M : Rank α) (A H : Mask α) (u v p : α)
    (sub : Sub (add v (add u A)) H) (gain : M.r H < M.r (add p H)) :
    p ≠ u ∧ p ≠ v ∧ M.r A < M.r (add p A) := by
  have fresh : ¬ H p := by
    intro h
    have e : add p H = H := by funext i; unfold add; grind
    rw [e] at gain
    omega
  have hu := sub u (.inr (.inl rfl))
  have hv := sub v (.inl rfl)
  exact ⟨fun e => fresh (e.symm ▸ hu),fun e => fresh (e.symm ▸ hv),
    Rank.smaller (fun i hi => sub i (.inr (.inr hi))) gain⟩

/-- Origins of old and transferred contacts still have unique
destinations, even across different common labels. -/
noncomputable def move (y : α) (next : Option α) (old : Option α) :=
  if old = some y then next else old

theorem transfer (D : α → Option α) (y : α) (next : Option α)
    (i a : α) (h : D i = some a ∧ a ≠ y ∨ D i = some y ∧ next = some a) :
    move y next (D i) = some a := by
  unfold move
  grind

theorem distinct (D : α → Option α) (a b i j : α) (ne : a ≠ b)
    (left : D i = some a) (right : D j = some b) : i ≠ j := by grind

/-- One witness per failed pair. Each triple of witnesses settles
one of its members. Allow two leftovers per distinct contact pair. -/
theorem reduction (m next pairs singles failed triples k g : Nat)
    (partition : 2*pairs + singles ≤ m) (few : singles ≤ 2*k)
    (fl : failed ≤ pairs) (grouped : failed ≤ 3*triples + 2*g)
    (retire : next + pairs + triples ≤ 2*pairs + singles + failed) :
    6*next ≤ 5*m + 2*k + 4*g := by omega

theorem amortize (m next k rest g : Nat)
    (reduce : 6*next ≤ 5*m + 2*k + 4*g)
    (drop : 4*rest ≤ 3*k) :
    m + (6*next + 8*rest) ≤ 6*m + 8*k + 4*g := by omega
end LinearMatroid.PivotTriples
