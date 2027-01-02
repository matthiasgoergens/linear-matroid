import Std

/-! A dual certificate for missing rows after taking a projection.
The two matching hypotheses are permutations, so no iteration bound
on alternating walks is needed. -/
namespace LinearMatroid.ProjectionRoutes
variable {α : Type}

theorem permSum {l m : List Nat} (h : l.Perm m) : l.sum = m.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp; omega
  | trans _ _ a b => exact a.trans b

def mass (v : α → Nat) (l : List α) := (l.map v).sum

theorem arcSum (v cost : α → Nat) (f : α → α) (l : List α)
    (arc : ∀ x ∈ l, v x ≤ cost x + v (f x)) :
    mass v l ≤ mass cost l + mass v (l.map f) := by
  induction l with
  | nil => simp [mass]
  | cons x l ih =>
    have h := arc x (by simp)
    specialize ih (fun y m => arc y (by simp [m]))
    simp [mass] at *
    omega

theorem sourceSum (v : α → Nat) (d : Nat) (s : List α)
    (src : ∀ x ∈ s, d ≤ v x) : d*s.length ≤ mass v s := by
  induction s with
  | nil => simp
  | cons x l ih =>
    have := src x (by simp)
    specialize ih (fun y m => src y (by simp [m]))
    simp [mass,Nat.mul_succ] at *
    omega

/-- X is partitioned into projected drops, misses outside the known
rows, and other misses. C and outside partition the winning columns.
Allow a terminal toll even on an omitted column. -/
theorem charge (X C outside misses other : List α)
    (full back : α → α) (v cost : α → Nat) (d : Nat)
    (perfect : (X.map full).Perm (C ++ outside))
    (projected : X.Perm (C.map back ++ misses ++ other))
    (forward : ∀ x ∈ X, v x ≤ cost x + v (full x))
    (reverse : ∀ y ∈ C, v y ≤ cost y + v (back y))
    (terminal : ∀ y ∈ outside, v y ≤ cost y)
    (source : ∀ x ∈ misses, d ≤ v x) :
    d * misses.length ≤ mass cost X + mass cost C + mass cost outside := by
  have a := arcSum v cost full X forward
  have b := arcSum v cost back C reverse
  have c := sourceSum v d misses source
  have e : mass v outside ≤ mass cost outside := by
    clear perfect
    induction outside with
    | nil => simp [mass]
    | cons y l ih =>
      have := terminal y (by simp)
      specialize ih (fun z m => terminal z (by simp [m]))
      simp [mass] at *
      omega
  have h := permSum (perfect.map v)
  have g := permSum (projected.map v)
  simp only [mass,List.map_append,List.sum_append,List.map_map] at *
  omega

theorem prediction (lost extra misses separated overflow : Nat)
    (shrink : lost ≤ overflow) (replace : extra ≤ lost)
    (routes : misses ≤ separated) :
    (misses + lost) + extra ≤ separated + 2*overflow := by omega
end LinearMatroid.ProjectionRoutes
