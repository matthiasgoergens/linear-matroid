import Std

/-! Dyadic matching charges, sparse cover queries and price rounding. -/
namespace LinearMatroid.PricedWitness
open Classical
noncomputable section
variable {α β : Type}

def total (xs : List α) (f : α → Rat) := (xs.map f).sum

theorem mono (xs : List α) (f g : α → Rat) (h : ∀ x ∈ xs, f x ≤ g x) :
    total xs f ≤ total xs g := by
  induction xs with
  | nil => exact Rat.le_refl
  | cons x xs ih =>
    specialize ih (fun y m => h y (by simp [m]))
    have hx := h x (by simp)
    change f x + total xs f ≤ g x + total xs g
    grind

theorem add (xs : List α) (f g : α → Rat) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs with
  | nil => simp [total]; grind
  | cons x xs ih =>
    unfold total at *
    simp only [List.map_cons,List.sum_cons,ih]
    grind

theorem swap (xs : List α) (ys : List β) (f : α → β → Rat) :
    total xs (fun x => total ys (f x)) = total ys (fun y => total xs (fun x => f x y)) := by
  induction xs with
  | nil =>
    change 0 = total ys (fun _ => 0)
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      change 0 = (0:Rat) + total ys (fun _ => 0)
      grind
  | cons x xs ih =>
    change total ys (f x) + total xs (fun a => total ys (f a)) =
      total ys (fun y => f x y + total xs (fun a => f a y))
    rw [ih,add]

def charge (w l : Rat) : Rat := if l ≤ w then l else 0

/-- Increasing levels, with each successive level at least twice its predecessor. -/
theorem dyadic (ls : List Rat) (w : Rat) (nw : 0 ≤ w)
    (pos : ∀ l ∈ ls, 0 ≤ l) (sep : ls.Pairwise (fun a b => 2*a ≤ b)) :
    total ls (charge w) ≤ 2*w := by
  suffices h : ∀ b : Rat, (∀ l ∈ ls, b ≤ l) →
      total ls (charge w) ≤ 2*w-b ∨ total ls (charge w) = 0 by
    have := h 0 pos
    grind
  induction ls with
  | nil =>
    intro b _
    right
    rfl
  | cons l ls ih =>
    intro b cap
    have nl := pos l (by simp)
    have le := cap l (by simp)
    obtain ⟨front,rest⟩ := List.pairwise_cons.mp sep
    specialize ih (fun a m => pos a (by simp [m])) rest (2*l) front
    change charge w l + total ls (charge w) ≤ 2*w-b ∨
      charge w l + total ls (charge w) = 0
    by_cases e : l ≤ w
    · rw [show charge w l = l by simp [charge,e]]
      grind
    · rw [show charge w l = 0 by simp [charge,e]]
      grind

/-- If each matching at level l charges distinct endpoints of greedy
edges priced at least l, the sum of matching prices is bounded. -/
theorem layers (ls ws : List Rat) (mass : Rat → Rat)
    (pos : ∀ l ∈ ls, 0 ≤ l) (sep : ls.Pairwise (fun a b => 2*a ≤ b))
    (nw : ∀ w ∈ ws, 0 ≤ w)
    (pack : ∀ l ∈ ls, mass l ≤ total ws (fun w => charge w l)) :
    total ls mass ≤ 2 * ws.sum := by
  apply Rat.le_trans (mono ls mass _ pack)
  rw [swap ls ws (fun l w => charge w l)]
  clear pack
  induction ws with
  | nil => simp [total]
  | cons w ws ih =>
    specialize ih (fun x m => nw x (by simp [m]))
    have h := dyadic ls w (nw w (by simp)) pos sep
    change total ls (charge w) + total ws (fun v => total ls (charge v)) ≤ 2 * (w + ws.sum)
    grind

/-- At one price band, testing rows in the row cover against all
kept keys, and all other rows against the key cover, loses no hit. -/
theorem restrict (active : α → β → Prop) (kept : β → Prop)
    (r : α → Prop) (k : β → Prop)
    (cover : ∀ x y, active x y → r x ∨ k y) (x : α) :
    (∃ y, kept y ∧ active x y) ↔
      ∃ y, (r x ∨ k y) ∧ kept y ∧ active x y := by
  constructor
  · rintro ⟨y,a,b⟩
    exact ⟨y,cover x y b,a,b⟩
  · rintro ⟨y,_,a,b⟩
    exact ⟨y,a,b⟩

/-- The inverse scale charge on one subsample. x is the mass of
the optimum matching retained, c is the largest edge, and m the
total mass. After division by b*m, take expectations and use the
variance of x. -/
theorem inverse (m c x b : Rat) (pos : 0 < m) (nc : 0 ≤ c) (top : c ≤ b)
    (_nx : 0 ≤ x) (sub : x ≤ b) :
    c*m*m ≤ 32*b*c*m + 1024*b*(x-m/16)*(x-m/16) := by
  have nb : 0 ≤ b := by grind
  have sq : 0 ≤ (x-m/16)*(x-m/16) := by
    by_cases e : 0 ≤ x-m/16
    · exact Rat.mul_nonneg e e
    · have f : 0 ≤ m/16-x := by grind
      have := Rat.mul_nonneg f f
      grind
  have bc := Rat.mul_nonneg nb sq
  by_cases e : 32*b ≤ m
  · have u : 0 ≤ m-32*x := by grind
    have v : 0 ≤ 3*m-32*x := by grind
    have f := Rat.mul_nonneg nb (Rat.mul_nonneg u v)
    have g := Rat.mul_nonneg (show 0 ≤ b-c by grind)
      (Rat.mul_nonneg (show 0 ≤ m by grind) (show 0 ≤ m-32*b by grind))
    have extra := Rat.mul_nonneg nb (Rat.mul_nonneg nb (show 0 ≤ m by grind))
    grind
  · have h := nc
    have := Rat.mul_nonneg h (Rat.mul_nonneg (show 0 ≤ m by grind)
        (show 0 ≤ 32*b-m by grind))
    grind

theorem expectation (m b layer : Rat)
    (base : b ≤ m + 34*(m/2)) (upper : layer ≤ 8*m) :
    b + 2*layer ≤ 34*m := by grind

theorem overhead (m u first cost d : Rat) (nd : 0 ≤ d)
    (est : u ≤ 34*m) (balance : first ≤ m)
    (rounding : cost ≤ (1+d)*first + d*u) :
    cost ≤ (1+35*d)*m := by
  have := Rat.mul_nonneg nd (show 0 ≤ 34*m-u by grind)
  have := Rat.mul_nonneg nd (show 0 ≤ m-first by grind)
  grind

end
end LinearMatroid.PricedWitness
