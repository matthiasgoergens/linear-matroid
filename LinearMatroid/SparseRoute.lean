import Std

/-! Sparse representation at the first cut where a smaller budget fails.
Group a competing tuple by its prefix classes, omitting the zero class. -/
namespace LinearMatroid.SparseRoute

variable {F : Type} [Zero F] [DecidableEq F]
variable (total : List F → F)

def active (xs : List (List F)) : List F :=
  (xs.map total).filter (· != 0)

theorem count (empty : total [] = 0) (xs : List (List F)) :
    (active total xs).length ≤ xs.flatten.length := by
  induction xs with
  | nil => simp [active]
  | cons x xs ih =>
    cases x with
    | nil => simpa [active, empty] using ih
    | cons f fs =>
      simp only [active, List.map_cons, List.filter_cons, List.flatten_cons,
        List.length_append, List.length_cons] at *
      split <;> (try simp only [List.length_cons]) <;> omega

/-- At a tight budget every active class contains exactly one term.
The flattening is in class order, allowing arbitrary original term order. -/
theorem forced (empty : total [] = 0) (one : ∀ f, total [f] = f)
    (xs : List (List F)) (tight : xs.flatten.length ≤ (active total xs).length) :
    xs.flatten = active total xs := by
  induction xs with
  | nil => simp [active]
  | cons x xs ih =>
    have bound := count total empty xs
    have step : active total (x :: xs) =
        if total x != 0 then total x :: active total xs else active total xs := by
      simp [active, List.filter_cons]
    rw [step] at tight ⊢
    simp only [List.flatten_cons, List.length_append] at tight ⊢
    cases x with
    | nil =>
      simp [empty] at tight ⊢
      apply ih; simpa using tight
    | cons f fs =>
      split at tight
      · rename_i h
        rw [ite_eq_left h]
        simp only [List.length_cons] at tight
        have nil : fs = [] := List.eq_nil_of_length_eq_zero (by omega)
        rw [nil, one, ih (by omega)]
        rfl
      · simp only [List.length_cons] at tight
        omega

theorem firstFailure (empty : total [] = 0) (one : ∀ f, total [f] = f)
    (xs : List (List F)) (root : List F) (k : Nat)
    (need : k ≤ (active total xs).length)
    (budget : xs.flatten.length + root.length ≤ k) :
    root = [] ∧ xs.flatten = active total xs ∧ (active total xs).length = k := by
  have := count total empty xs
  exact ⟨List.eq_nil_of_length_eq_zero (by omega), forced total empty one xs (by omega),
    by omega⟩

end LinearMatroid.SparseRoute
