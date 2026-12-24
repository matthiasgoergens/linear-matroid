import Std

/-! A fixed ordered top-k report can notice an adjacent flip only
near the front. Thinning the blockers preserves that comparison
even when the two queried labels are no longer adjacent. -/
namespace LinearMatroid.ExtremaShadow
variable {α : Type}

def report (f : α → Bool) (k : Nat) (xs : List α) := (xs.filter f).take k

theorem exposed (f : α → Bool) (k : Nat) (l r : List α) (x y : α)
    (h : report f k (l ++ x :: y :: r) ≠ report f k (l ++ y :: x :: r)) :
    f x = true ∧ f y = true ∧ (l.filter f).length < k := by
  have both : f x = true ∧ f y = true := by
    cases a : f x <;> cases b : f y <;> simp [report,a,b] at *
  refine ⟨both.1,both.2,?_⟩
  apply Nat.lt_of_not_ge
  intro le
  apply h
  simp only [report,List.filter_append,List.take_append_of_le_length le]

/-- Filter the ordered output to the two endpoints. The earlier
endpoint is present even if the other one falls off the end. -/
theorem decode (f pair : α → Bool) (k : Nat) (l r : List α) (x : α)
    (pass : f x = true) (endpoint : pair x = true)
    (none : ∀ z ∈ l, pair z = false) (room : (l.filter f).length < k) :
    ((report f k (l ++ x :: r)).filter pair).head? = some x := by
  have e : (l.filter f).filter pair = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro z hz
    simp [none z (List.mem_filter.mp hz).1]
  simp only [report,List.filter_append,List.filter_cons,pass,↓reduceIte]
  rw [List.take_append, List.take_of_length_le (Nat.le_of_lt room)]
  obtain ⟨j,hj⟩ : ∃ j, k - (l.filter f).length = j+1 :=
    ⟨k - (l.filter f).length - 1, by omega⟩
  simp [hj,List.filter_append,e,endpoint]

/-- A single exposure witness works for every reordering whose
earlier eligible labels fit inside the old eligible prefix. -/
theorem transfer (f pair : α → Bool) (k : Nat) (l r a b : List α) (x y z : α)
    (h : report f k (l ++ x :: y :: r) ≠ report f k (l ++ y :: x :: r))
    (which : z = x ∨ z = y) (endpoint : pair z = true)
    (none : ∀ w ∈ a, pair w = false)
    (nd : (a.filter f).Nodup) (sub : a.filter f ⊆ l.filter f) :
    ((report f k (a ++ z :: b)).filter pair).head? = some z := by
  obtain ⟨u,v,w⟩ := exposed f k l r x y h
  exact decode f pair k a b z (by grind) endpoint none
    (Nat.lt_of_le_of_lt (nd.length_le_of_subset sub) w)

/-- Two independent eight-sided dice choose labels for T on one
other block. Reserve exactly a quarter of outcomes for the blocking
side, including every nonempty selection. -/
def mark (i j : Fin 8) : Nat :=
  if i = 0 ∨ j = 0 ∨ (i = 1 ∧ j = 1) then 0
  else if i.val ≤ 4 ∨ (i.val = 5 ∧ j.val ≤ 5) then 1 else 2

theorem coupled (i j : Fin 8) (sel : i = 0 ∨ j = 0) : mark i j = 0 := by
  rcases sel with h | h <;> simp [mark,h]

def count (c : Nat) :=
  (((List.finRange 8).flatMap fun i => (List.finRange 8).map fun j =>
    mark i j).filter (· == c)).length

theorem masses : count 0 = 16 ∧ count 1 = 32 ∧ count 2 = 16 := by decide

/-- Summed over 2r² addresses, at most a quarter may be unexposed
on the paired experiment. The middle bucket has mass one half.
The shadow experiment chooses a side and retains both endpoints. -/
theorem density (r missed middle edges : Rat)
    (accuracy : missed ≤ r*r/2)
    (inside : r*r ≤ missed + middle)
    (thinning : middle ≤ 128*edges) :
    r*r ≤ 256*edges := by grind

end LinearMatroid.ExtremaShadow
